use orchard::circuit::RecoveryBenchmarkFixture;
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

fn run(_assets: &Path, name: &str, workers: usize) -> Result<(f64, f64, usize), String> {
    let count: usize = name.strip_prefix("hinoki@").unwrap().parse().unwrap();
    let start = Instant::now();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(workers)
        .build()
        .unwrap();
    let verifier = rayon::ThreadPoolBuilder::new()
        .num_threads(workers)
        .build()
        .unwrap();
    let setup = Instant::now();
    let fixture = pool.install(RecoveryBenchmarkFixture::build);
    let setup_ms = setup.elapsed().as_secs_f64() * 1000.;
    let prep_ms = start.elapsed().as_secs_f64() * 1000.;
    let setup_peak = benchmark_peak();
    let mut samples = Vec::new();
    let mut last = (0., 0., 0);
    let mut proof_peak = None;
    for i in 0..count {
        let thermal_before = benchmark_thermal();
        if i == 0 {
            benchmark_sampling_start();
        }
        let t = Instant::now();
        let proof = pool.install(|| fixture.prove().map(|p| p.to_bytes()))?;
        let prove = t.elapsed().as_secs_f64();
        if i == 0 {
            proof_peak = Some(benchmark_sampling_end());
        }
        benchmark_proof_generated();
        let peak = benchmark_peak();
        let t = Instant::now();
        if !verifier.install(|| fixture.decode_and_verify(&proof)) {
            return Err("Verification failed".into());
        }
        let verify = t.elapsed().as_secs_f64();
        let verified_peak = benchmark_peak();
        samples.push(
            json!({"sample":i+1,"prove_ms":prove*1000.,"verify_ms":verify*1000.,
            "bytes":proof.len(),"peak_prove_bytes":peak,"peak_verified_bytes":verified_peak,
            "thermal_before":thermal_before,"thermal_after":benchmark_thermal()}),
        );
        last = (prove, verify, proof.len());
    }
    publish(
        &json!({"case":"hinoki","workers":workers,"verify_workers":workers,
        "halo2":"687299c0d0002c7cc9521eb68eef061ad8ff9f05","orchard":"b1914ed266ba738fe560aa1ad8272015daef4d0f",
        "packed_words":fixture.packed_words(),"columns":fixture.opening_columns(),
        "prep_ms":prep_ms,"setup_ms":setup_ms,"setup_peak_bytes":setup_peak,"proof_sampled_bytes":proof_peak,"samples":samples}),
    )?;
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
