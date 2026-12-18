//! Time kernel loading in a fresh process: `load_bench <circuit.iwk|recovery.bin> <workers> [repetitions]`.
use epoch_joinsplit::{composition::build_qos_pool, r1cs::KernelCircuit};
use std::time::Instant;

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let path = args
        .next()
        .ok_or("usage: load_bench <circuit.iwk|recovery.bin> <workers> [repetitions]")?;
    let workers: usize = args
        .next()
        .ok_or("workers")?
        .parse()
        .map_err(|e| format!("{e}"))?;
    let pool = build_qos_pool(workers);
    let reps: usize = args.next().map_or(1, |r| r.parse().unwrap_or(1));
    for _ in 0..reps {
        let t = Instant::now();
        let kernel = pool.install(|| {
            if path.ends_with(".bin") {
                KernelCircuit::load_recovery(&path)
            } else {
                KernelCircuit::load(&path)
            }
        })?;
        let ms = t.elapsed().as_secs_f64() * 1e3;
        println!(
            "workers={workers} load_ms={ms:.1} digest={}",
            hex(kernel.digest())
        );
    }
    Ok(())
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
