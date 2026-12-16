// Common Android harness. The staging script supplies the per-system run function.
use std::time::Instant;

/// High-water mark of the resident set size, in bytes.
fn resident_peak() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let line = status.lines().find(|l| l.starts_with("VmHWM:")).unwrap();
    let kb: u64 = line.split_whitespace().nth(1).unwrap().parse().unwrap();
    kb * 1024
}

fn measure(preparing: Instant, prove: impl FnOnce() -> Vec<u8>, verify: impl FnOnce(&[u8])) {
    let prep = preparing.elapsed();
    let prepared = resident_peak();
    // Reset only the high-water mark. Prepared state stays resident.
    std::fs::write("/proc/self/clear_refs", "5").unwrap();
    let start = Instant::now();
    let bytes = prove();
    let proving = start.elapsed();
    let peak = resident_peak();
    assert!(peak > 0);
    let start = Instant::now();
    verify(&bytes);
    let verifying = start.elapsed();
    println!(
        "{},{},{},{},{},{}",
        prep.as_secs_f64() * 1e3,
        proving.as_secs_f64() * 1e3,
        verifying.as_secs_f64() * 1e3,
        bytes.len(),
        peak,
        peak.max(prepared)
    );
}

fn main() {
    let workers: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!(workers > 0);
    let preparing = Instant::now();
    rayon::ThreadPoolBuilder::new()
        .num_threads(workers)
        .build_global()
        .unwrap();
    run(preparing, workers);
}

include!("case.rs");
