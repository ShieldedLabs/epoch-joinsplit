use epoch_joinsplit::{
    composition::{
        MAGIC, MAX_PROOF_BYTES, RecoveryCircuit, RecoveryKey, build_qos_pool, generate_setup,
    },
    outer::{PROTOCOL_DOMAIN, STAGES},
    r1cs::circuit::KernelCircuit,
    recovery as proof,
};
use serde_json::json;
use std::ffi::{CStr, c_char};
use std::{path::Path, time::Instant};

unsafe extern "C" {
    safe fn benchmark_sampling_start();
    safe fn benchmark_sampling_end() -> i64;
    safe fn benchmark_peak() -> i64;
    safe fn benchmark_thermal() -> i32;
    safe fn benchmark_proof_generated();
    fn benchmark_details(record: *const std::ffi::c_char);
}

fn publish(report: &serde_json::Value) -> Result<(), String> {
    let record = std::ffi::CString::new(report.to_string()).map_err(|e| e.to_string())?;
    // The synchronous Objective-C callback copies the bytes before returning.
    unsafe {
        benchmark_details(record.as_ptr());
    }
    Ok(())
}

fn run(assets: &Path, name: &str, workers: usize) -> Result<(f64, f64, usize), String> {
    let (case, count) = name.rsplit_once('@').unwrap_or((name, "4"));
    let trials = count.parse::<usize>().map_err(|e| e.to_string())?;
    if !(1..=20).contains(&trials) || workers == 0 {
        return Err("expected 1 to 20 trials and a positive worker count".into());
    }
    let wire = std::str::from_utf8(MAGIC).unwrap();
    if case != wire.to_ascii_lowercase() {
        return Err(format!("expected {}", wire.to_ascii_lowercase()));
    }
    let start = Instant::now();
    build_qos_pool(workers).install(|| measure(assets, case, trials, start))
}

fn measure(
    assets: &Path,
    case: &str,
    trials: usize,
    start: Instant,
) -> Result<(f64, f64, usize), String> {
    let workers = rayon::current_num_threads();
    let file = "recovery.iwk";
    let kernel = KernelCircuit::load(assets.join(file))?;
    let load_ms = start.elapsed().as_secs_f64() * 1000.;
    let setup = Instant::now();
    let setup_bytes = generate_setup()?;
    let kernel = RecoveryCircuit::compile(kernel)?;
    let key = RecoveryKey::new(&kernel, &setup_bytes)?;
    let blowups = STAGES.map(|s| s.n() / s.k);
    let setup_ms = setup.elapsed().as_secs_f64() * 1000.;
    let setup_peak = benchmark_peak();
    // Include fixture I/O in load-to-first-proof, and public parsing in every sample.
    let statement = std::fs::read(assets.join("public.bin")).map_err(|e| e.to_string())?;
    let private = std::fs::read(assets.join("private.bin")).map_err(|e| e.to_string())?;
    let prep_ms = start.elapsed().as_secs_f64() * 1000.;
    let mut first_proof_ms = 0.;
    let mut proof_peak = None;
    let mut samples = Vec::new();
    let mut last = (0., 0., 0);
    for i in 0..trials {
        let thermal_before = benchmark_thermal();
        if i == 0 {
            benchmark_sampling_start();
        }
        let begin = Instant::now();
        let public = proof::parse_public_words(&statement)?;
        let (bytes, tm) = key.prove_with_timings(&public, &private)?;
        let prove = begin.elapsed().as_secs_f64();
        if i == 0 {
            first_proof_ms = start.elapsed().as_secs_f64() * 1000.;
            proof_peak = Some(benchmark_sampling_end());
        }
        benchmark_proof_generated();
        let peak = benchmark_peak();
        let t = Instant::now();
        key.verify(&public, &bytes)?;
        let verify = t.elapsed().as_secs_f64();
        let verified_peak = benchmark_peak();
        if peak <= 0 || verified_peak < peak {
            return Err("missing physical footprint".into());
        }
        samples.push(json!({
            "sample":i+1, "prove_ms":prove*1000., "verify_ms":verify*1000.,
            "witness_ms":tm.witness_ms, "inner_bridge_ms":tm.inner_bridge_ms,
            "outer_ms":tm.outer_ms, "bytes":bytes.len(), "max_bytes":MAX_PROOF_BYTES,
            "peak_prove_bytes":peak,"peak_verified_bytes":verified_peak,
            "thermal_before":thermal_before,"thermal_after":benchmark_thermal()
        }));
        last = (prove, verify, bytes.len());
    }
    let report = json!({
        "wire":std::str::from_utf8(MAGIC).unwrap(), "protocol":PROTOCOL_DOMAIN,
        "setup":if setup_bytes.is_empty() { "none" } else { "fresh_per_launch" },
        "case":case,"kernel":file,"digest":kernel.kernel_digest().iter().map(|b|format!("{b:02x}")).collect::<String>(),
        "blowups":blowups,"workers":workers,"verify_workers":workers,
        "prep_ms":prep_ms,"load_ms":load_ms,"setup_ms":setup_ms,"load_to_first_proof_ms":first_proof_ms,
        "programs_in_load":true,"programs_ms":0.0,
        "proof_sampled_bytes":proof_peak,"setup_peak_bytes":setup_peak,"samples":samples});
    publish(&report)?;
    Ok(last)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn device_case(
    assets: *const c_char,
    case_name: *const c_char,
    workers: usize,
    result: *mut f64,
) -> i32 {
    let assets = unsafe { CStr::from_ptr(assets) }.to_str().unwrap();
    let name = unsafe { CStr::from_ptr(case_name) }.to_str().unwrap();
    match run(std::path::Path::new(assets), name, workers) {
        Ok((prove, verify, bytes)) => {
            unsafe { std::slice::from_raw_parts_mut(result, 3) }.copy_from_slice(&[
                prove,
                verify,
                bytes as f64,
            ]);
            0
        }
        Err(error) => {
            eprintln!("{error}");
            1
        }
    }
}
