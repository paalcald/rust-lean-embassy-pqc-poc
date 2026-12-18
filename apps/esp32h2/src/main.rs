//! Runs the verified `mlkem-field` crate on an ESP32-H2 under Embassy.
#![no_std]
#![no_main]

use core::hint::black_box;

use embassy_executor::Spawner;
use embassy_futures::yield_now;
use embassy_time::{Duration, Instant, TICK_HZ, Timer};
use esp_backtrace as _;
use esp_hal::{clock::CpuClock, timer::timg::TimerGroup};
use esp_println::println;
use mlkem_field::{FieldElement, N, NttPolynomial, Polynomial, Q};

esp_bootloader_esp_idf::esp_app_desc!();

const CPU_MHZ: u64 = 96;
const BENCH_ITERATIONS: u32 = 1_000_000;
const NTT_ITERATIONS: u32 = 2_000;

#[esp_rtos::main]
async fn main(spawner: Spawner) -> ! {
    let peripherals = esp_hal::init(esp_hal::Config::default().with_cpu_clock(CpuClock::max()));
    let timers = TimerGroup::new(peripherals.TIMG0);
    esp_rtos::start(timers.timer0);

    println!("mlkem-field on ESP32-H2");
    benchmark();
    benchmark_ntt();

    spawner.spawn(heartbeat().unwrap());
    let started = Instant::now();
    let mismatches = check_every_pair().await;
    println!(
        "checked all {} pairs in {} ms: {} mismatches",
        u32::from(Q) * u32::from(Q),
        started.elapsed().as_millis(),
        mismatches
    );
    let ntt_mismatches = check_ntt().await;
    println!("checked the NTT of all {N} unit polynomials, both ways: {ntt_mismatches} mismatches");
    println!(
        "{}",
        if mismatches + ntt_mismatches == 0 {
            "PASS"
        } else {
            "FAIL"
        }
    );

    loop {
        Timer::after(Duration::from_secs(60)).await;
    }
}

/// Shows that other tasks keep running during the check.
#[embassy_executor::task]
async fn heartbeat() {
    loop {
        Timer::after(Duration::from_secs(1)).await;
        println!("heartbeat at {} ms", Instant::now().as_millis());
    }
}

/// Compares `add`, `sub` and `mul` with plain integer arithmetic for every
/// pair of field elements, and returns the number of wrong results.
async fn check_every_pair() -> u32 {
    let q = u32::from(Q);
    let mut mismatches = 0;
    for a in 0..Q {
        let x = element(a);
        for b in 0..Q {
            let y = element(b);
            let (a, b) = (u32::from(a), u32::from(b));
            let correct = u32::from(x.add(y).value()) == (a + b) % q
                && u32::from(x.sub(y).value()) == (a + q - b) % q
                && u32::from(x.mul(y).value()) == a * b % q;
            mismatches += u32::from(!correct);
        }
        yield_now().await;
    }
    mismatches
}

/// Checks the NTT against its definition for each unit polynomial `X^k`, and
/// that the inverse restores it. The NTT is linear, so these determine it.
async fn check_ntt() -> u32 {
    let zero = element(0);
    // The definition gives `root(i)^(k / 2)` at position `2 * i + k % 2`, and 0 elsewhere.
    let roots: [FieldElement; 128] = core::array::from_fn(|i| {
        let exponent = 2 * ((i as u8).reverse_bits() >> 1) as u32 + 1;
        (0..exponent).fold(element(1), |product, _| product.mul(element(17)))
    });
    let mut powers = [element(1); 128];
    let mut mismatches = 0;
    for k in 0..N {
        let mut f = Polynomial([zero; N]);
        f.0[k] = element(1);
        let mut expected = NttPolynomial([zero; N]);
        for i in 0..128 {
            expected.0[2 * i + k % 2] = powers[i];
            if k % 2 == 1 {
                powers[i] = powers[i].mul(roots[i]);
            }
        }
        let f_hat = black_box(f).ntt();
        mismatches += u32::from(f_hat != expected || f_hat.inverse_ntt() != f);
        yield_now().await;
    }
    mismatches
}

fn benchmark_ntt() {
    let mut f = Polynomial(core::array::from_fn(|i| element(i as u16 * 13)));
    let (mut forward, mut inverse) = (0, 0);
    for _ in 0..NTT_ITERATIONS {
        let started = Instant::now();
        let f_hat = black_box(black_box(f).ntt());
        let halfway = Instant::now();
        f = black_box(f_hat.inverse_ntt());
        forward += (halfway - started).as_ticks();
        inverse += halfway.elapsed().as_ticks();
    }
    for (name, ticks) in [("ntt", forward), ("inverse_ntt", inverse)] {
        let cycles = ticks * CPU_MHZ * 1_000_000 / TICK_HZ / u64::from(NTT_ITERATIONS);
        println!("  {name}: {cycles} cycles, {} us", cycles / CPU_MHZ);
    }
}

fn benchmark() {
    let y = element(1234);
    let baseline = time_chain(black_box);
    println!("time per operation, loop overhead subtracted:");
    report("add", time_chain(|x| x.add(black_box(y))), baseline);
    report("sub", time_chain(|x| x.sub(black_box(y))), baseline);
    report(
        "mul (Barrett)",
        time_chain(|x| x.mul(black_box(y))),
        baseline,
    );
    report(
        "mul (hardware divide)",
        time_chain(|x| {
            let product = u32::from(x.value()) * u32::from(black_box(y).value());
            element((product % black_box(u32::from(Q))) as u16)
        }),
        baseline,
    );
}

/// Microseconds taken by `BENCH_ITERATIONS` calls, each fed the previous result.
fn time_chain(operation: impl Fn(FieldElement) -> FieldElement) -> u64 {
    let mut x = element(1);
    let started = Instant::now();
    for _ in 0..BENCH_ITERATIONS {
        x = operation(black_box(x));
    }
    black_box(x);
    started.elapsed().as_micros()
}

fn report(name: &str, micros: u64, baseline: u64) {
    let tenths = micros.saturating_sub(baseline) * CPU_MHZ * 10 / u64::from(BENCH_ITERATIONS);
    println!("  {name}: {}.{} cycles", tenths / 10, tenths % 10);
}

fn element(value: u16) -> FieldElement {
    FieldElement::new(value).expect("value is below Q")
}
