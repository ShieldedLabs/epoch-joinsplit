//! Measure the time to load an exported kernel or its packed runtime image.
use epoch_joinsplit::{composition::build_qos_pool, r1cs::KernelCircuit};
use std::{num::NonZeroUsize, time::Instant};

fn main() -> Result<(), String> {
    const USAGE: &str = "usage: load_bench <circuit.iwk|recovery.bin> <workers> [repetitions]";
    let mut args = std::env::args().skip(1);
    let path = args.next().ok_or(USAGE)?;
    let positive = |s: String| s.parse::<NonZeroUsize>().map_err(|_| USAGE);
    let workers = positive(args.next().ok_or(USAGE)?)?;
    let reps = args
        .next()
        .map(positive)
        .transpose()?
        .unwrap_or(NonZeroUsize::MIN);
    if args.next().is_some() {
        return Err(USAGE.into());
    }

    let pool = build_qos_pool(workers.get());
    for _ in 0..reps.get() {
        let start = Instant::now();
        let kernel = pool.install(|| {
            if path.ends_with(".bin") {
                KernelCircuit::load_recovery(&path)
            } else {
                KernelCircuit::load(&path)
            }
        })?;
        let ms = start.elapsed().as_secs_f64() * 1e3;
        println!(
            "workers={workers} load_ms={ms:.1} digest={}",
            blake3::Hash::from_bytes(*kernel.digest())
        );
    }
    Ok(())
}
