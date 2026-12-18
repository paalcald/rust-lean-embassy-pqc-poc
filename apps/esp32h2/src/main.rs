//! Runs the verified `mlkem-field` crate on an ESP32-H2 under Embassy.
#![no_std]
#![no_main]

use core::{arch::asm, hint::black_box};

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
const PRODUCTS: u32 = 100;
const TIMING_RUNS: u32 = 200;

#[esp_rtos::main]
async fn main(spawner: Spawner) -> ! {
    let peripherals = esp_hal::init(esp_hal::Config::default().with_cpu_clock(CpuClock::max()));
    let timers = TimerGroup::new(peripherals.TIMG0);
    esp_rtos::start(timers.timer0);

    println!("mlkem-field on ESP32-H2");
    benchmark();
    benchmark_ntt();
    benchmark_products();

    let constant_time = check_timing();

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
    let product_mismatches = check_products().await;
    println!("checked {PRODUCTS} full products: {product_mismatches} mismatches");
    println!(
        "{}",
        if constant_time && mismatches + ntt_mismatches + product_mismatches == 0 {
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

/// Checks that the NTT, its inverse and `multiply` take exactly the same time
/// for very different inputs. This is a measurement, not a proof.
fn check_timing() -> bool {
    // SAFETY: these registers only configure the CPU's performance counter,
    // which nothing else here uses: count cycles, and start counting.
    unsafe { asm!("csrwi 0x7e0, 1", "csrwi 0x7e1, 1") };

    let mut state = 7u32;
    let mut random = || {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        element((state >> 16) as u16 % Q)
    };
    let inputs: [[FieldElement; N]; 9] = [
        core::array::from_fn(|_| random()), // warm-up, not compared
        [element(0); N],
        [element(1); N],
        [element(Q - 1); N],
        core::array::from_fn(|i| element(u16::from(i == 0))),
        core::array::from_fn(|_| random()),
        core::array::from_fn(|_| random()),
        core::array::from_fn(|_| random()),
        core::array::from_fn(|_| random()),
    ];

    println!("timing for {} kinds of input:", inputs.len() - 1);
    let ntt = same_time("ntt", &inputs, |a| {
        black_box(Polynomial(*a).ntt());
    });
    let inverse = same_time("inverse_ntt", &inputs, |a| {
        black_box(NttPolynomial(*a).inverse_ntt());
    });
    let multiply = same_time("multiply", &inputs, |a| {
        black_box(NttPolynomial(*a).multiply(&NttPolynomial(*a)));
    });
    ntt && inverse && multiply
}

/// Times `operation` on each input, and on a control where every input is the
/// same. Memory addresses and the position in the loop can shift a time by a few
/// cycles, so both runs use one buffer, and each input is compared with the
/// control at its own position. The first position varies by a cycle even when
/// nothing changes, so it only serves as a warm-up.
fn same_time<const K: usize>(
    name: &str,
    inputs: &[[FieldElement; N]; K],
    operation: impl Fn(&[FieldElement; N]),
) -> bool {
    let mut buffer = [inputs[K - 1]; K];
    let [control, times] = [buffer, *inputs].map(|set| {
        buffer = set;
        lowest_times(black_box(&buffer), &operation)
    });
    let difference = (1..K).map(|i| times[i].abs_diff(control[i])).max();
    let difference = difference.unwrap_or(0);
    println!(
        "  {name}: {} cycles, inputs differ by up to {difference}",
        control[1]
    );
    difference == 0
}

/// The lowest time for each input over many runs, which leaves out interrupts.
#[inline(never)]
fn lowest_times<const K: usize>(
    inputs: &[[FieldElement; N]; K],
    operation: &impl Fn(&[FieldElement; N]),
) -> [u32; K] {
    let mut lowest = [u32::MAX; K];
    for _ in 0..TIMING_RUNS {
        for (input, lowest) in inputs.iter().zip(&mut lowest) {
            let started = cycles();
            operation(black_box(input));
            *lowest = cycles().wrapping_sub(started).min(*lowest);
        }
    }
    lowest
}

fn cycles() -> u32 {
    let count: u32;
    // SAFETY: reads the cycle counter. The fence waits for earlier memory accesses.
    unsafe { asm!("fence", "csrr {}, 0x7e2", out(reg) count) };
    count
}

/// Compares multiplication through the NTT with multiplying out modulo `X^256 + 1`.
async fn check_products() -> u32 {
    let mut state = 1u32;
    let mut random = || {
        Polynomial(core::array::from_fn(|_| {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            element((state >> 16) as u16 % Q)
        }))
    };
    let mut mismatches = 0;
    for _ in 0..PRODUCTS {
        let (f, g) = (random(), random());
        let product = f.ntt().multiply(&g.ntt()).inverse_ntt();
        mismatches += u32::from(product != schoolbook(&f, &g));
        yield_now().await;
    }
    mismatches
}

fn schoolbook(f: &Polynomial, g: &Polynomial) -> Polynomial {
    Polynomial(core::array::from_fn(|k| {
        // Each term is below 2^24 and there are 256, so neither sum overflows.
        let (mut plus, mut minus) = (0u32, 0u32);
        for (i, a) in f.0.iter().enumerate() {
            let term = |j: usize| u32::from(a.value()) * u32::from(g.0[j].value());
            if i <= k {
                plus += term(k - i);
            } else {
                minus += term(N + k - i);
            }
        }
        let q = u32::from(Q);
        element(((plus % q + q - minus % q) % q) as u16)
    }))
}

fn benchmark_products() {
    let f = Polynomial(core::array::from_fn(|i| element(i as u16 * 13)));
    let f_hat = f.ntt();
    report_micros("multiply (NTT domain)", 2_000, || {
        black_box(black_box(&f_hat).multiply(black_box(&f_hat)));
    });
    report_micros("full product through the NTT", 500, || {
        let (a, b) = (black_box(f).ntt(), black_box(f).ntt());
        black_box(a.multiply(&b).inverse_ntt());
    });
    report_micros("full product, schoolbook", 20, || {
        black_box(schoolbook(black_box(&f), black_box(&f)));
    });
}

fn report_micros(name: &str, iterations: u32, operation: impl Fn()) {
    let started = Instant::now();
    for _ in 0..iterations {
        operation();
    }
    let micros = started.elapsed().as_micros() / u64::from(iterations);
    println!("  {name}: {} cycles, {micros} us", micros * CPU_MHZ);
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
