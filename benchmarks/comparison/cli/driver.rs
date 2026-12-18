// Both systems and platforms time the same operations in the same order.
use std::time::Instant;

#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn pthread_set_qos_class_self_np(class: u32, priority: i32) -> i32;
    fn proc_reset_footprint_interval(pid: libc::pid_t) -> libc::c_int;
}

#[cfg(target_os = "macos")]
fn elevate() {
    // QOS_CLASS_USER_INTERACTIVE, as in the original timing runs.
    assert_eq!(unsafe { pthread_set_qos_class_self_np(0x21, 0) }, 0);
}

/// Reset only the interval peak, keeping prepared state resident.
/// Read both peaks before verification can affect either measurement.
#[cfg(target_os = "macos")]
fn start_interval() -> impl FnOnce() -> (u64, u64) {
    let pid = unsafe { libc::getpid() };
    assert_eq!(unsafe { proc_reset_footprint_interval(pid) }, 0);
    move || {
        let mut info = std::mem::MaybeUninit::<libc::rusage_info_v4>::uninit();
        // The kernel initializes the matching v4 structure on success.
        let peak = unsafe {
            assert_eq!(
                libc::proc_pid_rusage(pid, libc::RUSAGE_INFO_V4, info.as_mut_ptr().cast()),
                0
            );
            info.assume_init()
        };
        (
            peak.ri_interval_max_phys_footprint,
            peak.ri_lifetime_max_phys_footprint,
        )
    }
}

#[cfg(target_os = "android")]
fn start_interval() -> impl FnOnce() -> (u64, u64) {
    fn resident_peak() -> u64 {
        let status = std::fs::read_to_string("/proc/self/status").unwrap();
        let line = status.lines().find(|l| l.starts_with("VmHWM:")).unwrap();
        let kb: u64 = line.split_whitespace().nth(1).unwrap().parse().unwrap();
        kb * 1024
    }

    let prepared = resident_peak();
    std::fs::write("/proc/self/clear_refs", "5").unwrap();
    move || {
        let proving = resident_peak();
        (proving, proving.max(prepared))
    }
}

fn measure(preparing: Instant, prove: impl FnOnce() -> Vec<u8>, verify: impl FnOnce(&[u8])) {
    let prep = preparing.elapsed();
    let peaks = start_interval();
    let start = Instant::now();
    let bytes = prove();
    let proving = start.elapsed();
    let (peak, through_proof) = peaks();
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
        through_proof
    );
}

fn main() {
    #[cfg(target_os = "macos")]
    elevate();
    let workers: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!(workers > 0);
    let preparing = Instant::now();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(workers);
    #[cfg(target_os = "macos")]
    let pool = pool.start_handler(|_| elevate());
    pool.build_global().unwrap();
    run(preparing, workers);
}

include!("case.rs");
