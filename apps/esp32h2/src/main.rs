//! Runs the verified `mlkem-field` crate on an ESP32-H2 under Embassy.
#![no_std]
#![no_main]

use core::hint::black_box;

use embassy_executor::Spawner;
use embassy_futures::yield_now;
use embassy_time::{Duration, Instant, Timer};
use esp_backtrace as _;
use esp_hal::{clock::CpuClock, timer::timg::TimerGroup};
use esp_println::println;
use mlkem_field::{FieldElement, Q};

esp_bootloader_esp_idf::esp_app_desc!();

const CPU_MHZ: u64 = 96;
const BENCH_ITERATIONS: u32 = 1_000_000;

#[esp_rtos::main]
async fn main(spawner: Spawner) -> ! {
    let peripherals = esp_hal::init(esp_hal::Config::default().with_cpu_clock(CpuClock::max()));
    let timers = TimerGroup::new(peripherals.TIMG0);
    esp_rtos::start(timers.timer0);

    println!("mlkem-field on ESP32-H2");
    benchmark();

    spawner.spawn(heartbeat().unwrap());
    let started = Instant::now();
    let mismatches = check_every_pair().await;
    println!(
        "checked all {} pairs in {} ms: {} mismatches",
        u32::from(Q) * u32::from(Q),
        started.elapsed().as_millis(),
        mismatches
    );
    println!("{}", if mismatches == 0 { "PASS" } else { "FAIL" });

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
