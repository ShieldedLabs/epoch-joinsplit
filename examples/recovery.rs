//! End-to-end timing on the Recovery fixture.
use epoch_joinsplit::{
    composition::{
        MAGIC, RecoveryCircuit, RecoveryKey, build_qos_pool, elevate_current_thread_qos,
    },
    outer::{PROTOCOL_DOMAIN, SETUP_BYTES, STAGES},
    r1cs::KernelCircuit,
    recovery::parse_public_words,
};
use std::time::Instant;

/// Process-wide physical footprint, including the kernel and prepared key.
/// The high-water mark includes transient allocations between measurements.
#[cfg(target_os = "macos")]
fn footprint() -> Result<String, String> {
    let mut info = std::mem::MaybeUninit::<libc::rusage_info_v4>::uninit();
    // SAFETY: the requested version matches the destination. Only read it
    // after the kernel confirms that the call succeeded.
    let info = unsafe {
        if libc::proc_pid_rusage(
            libc::getpid(),
            libc::RUSAGE_INFO_V4,
            info.as_mut_ptr().cast(),
        ) != 0
        {
            return Err(std::io::Error::last_os_error().to_string());
        }
        info.assume_init()
    };
    Ok(format!(
        "{},{}",
        info.ri_phys_footprint, info.ri_lifetime_max_phys_footprint
    ))
}

#[cfg(not(target_os = "macos"))]
fn footprint() -> Result<String, String> {
    Ok(",".to_string())
}

fn main() -> Result<(), String> {
    elevate_current_thread_qos();
    let mut args = std::env::args().skip(1);
    let workers = args
        .next()
        .map_or(Ok(8), |x| x.parse())
        .map_err(|_| "expected worker count")?;
    let runs = args
        .next()
        .map_or(Ok(3usize), |x| x.parse())
        .map_err(|_| "expected run count")?;
    if workers == 0 || runs == 0 || args.next().is_some() {
        return Err("usage: recovery [positive workers] [positive runs]".into());
    }
    let launch = Instant::now();
    let kernel =
        build_qos_pool(workers).install(|| KernelCircuit::load("circuits/recovery.iwk"))?;
    let load_ms = launch.elapsed().as_secs_f64() * 1000.;
    println!(
        "wire={} protocol={PROTOCOL_DOMAIN} kernel_blake3={} setup=none os={} arch={} debug_assertions={}",
        std::str::from_utf8(MAGIC).unwrap(),
        blake3::Hash::from_bytes(*kernel.digest()),
        std::env::consts::OS,
        std::env::consts::ARCH,
        cfg!(debug_assertions)
    );
    let public = parse_public_words(include_bytes!("../fixtures/recovery/public.bin"))?;
    let private = include_bytes!("../fixtures/recovery/private.bin");
    let start = Instant::now();
    let compiled = RecoveryCircuit::compile(kernel)?;
    let key = RecoveryKey::new(&compiled, &[])?;
    let prover = key.prover(workers)?;
    println!(
        "setup_ms={:.3} shared_word_bytes={} public_setup_bytes={SETUP_BYTES}",
        start.elapsed().as_secs_f64() * 1000.,
        epoch_joinsplit::outer::WORD_LEN * 16
    );
    for (i, s) in STAGES.iter().enumerate() {
        println!(
            "stage={} anchors={} fresh={:?} queries={} ood_fields={}",
            i + 1,
            s.anchors,
            s.fresh,
            s.queries,
            s.ood_fields()
        );
    }
    let single = build_qos_pool(1);
    println!(
        "prover_workers={workers} default_verifier_workers={}",
        rayon::current_num_threads()
    );
    println!("prepared_current_and_peak_bytes={}", footprint()?);
    println!(
        "run,bytes,witness_ms,inner_bridge_ms,outer_ms,prove_ms,verify_default_ms,verify_one_ms,current_after_prove_bytes,peak_through_prove_bytes,current_after_verify_bytes,peak_through_verify_bytes"
    );
    let mut first_proof_ms = 0.;
    for i in 0..runs {
        let begin = Instant::now();
        let (bytes, t) = prover.prove_with_timings(&public, private)?;
        let prove = begin.elapsed().as_secs_f64() * 1000.;
        if i == 0 {
            first_proof_ms = launch.elapsed().as_secs_f64() * 1000.;
        }
        let through_prove = footprint()?;
        let verify = || key.verify(&public, &bytes);
        let mut times = [0.; 2];
        // Alternate the order so each pool sees the proof first equally often.
        for j in [i % 2, 1 - i % 2] {
            let start = Instant::now();
            if j == 0 {
                verify()?;
            } else {
                single.install(verify)?;
            }
            times[j] = start.elapsed().as_secs_f64() * 1000.;
        }
        println!(
            "{i},{},{:.3},{:.3},{:.3},{prove:.3},{:.3},{:.3},{through_prove},{}",
            bytes.len(),
            t.witness_ms,
            t.inner_bridge_ms,
            t.outer_ms,
            times[0],
            times[1],
            footprint()?
        );
    }
    eprintln!("load_including_operands_ms={load_ms:.3} load_to_first_proof_ms={first_proof_ms:.3}");
    Ok(())
}
