// Common macOS harness. The staging script supplies the per-system run function.
use std::time::Instant;

unsafe extern "C" {
    fn pthread_set_qos_class_self_np(class: u32, priority: i32) -> i32;
    fn proc_reset_footprint_interval(pid: libc::pid_t) -> libc::c_int;
}

fn elevate() {
    // QOS_CLASS_USER_INTERACTIVE, as in the original timing runs.
    assert_eq!(unsafe { pthread_set_qos_class_self_np(0x21, 0) }, 0);
}

fn measure(preparing: Instant, prove: impl FnOnce() -> Vec<u8>, verify: impl FnOnce(&[u8])) {
    let prep = preparing.elapsed();
    // Reset only the interval high-water mark. Prepared state stays resident.
    let pid = unsafe { libc::getpid() };
    assert_eq!(unsafe { proc_reset_footprint_interval(pid) }, 0);
    let start = Instant::now();
    let bytes = prove();
    let proving = start.elapsed();

    let mut info = std::mem::MaybeUninit::<libc::rusage_info_v4>::uninit();
    // The kernel initializes the matching v4 structure on success.
    let peak = unsafe {
        assert_eq!(
            libc::proc_pid_rusage(pid, libc::RUSAGE_INFO_V4, info.as_mut_ptr().cast()),
            0
        );
        info.assume_init()
    };
    assert!(peak.ri_interval_max_phys_footprint > 0);
    let start = Instant::now();
    verify(&bytes);
    let verifying = start.elapsed();
    println!(
        "{},{},{},{},{},{}",
        prep.as_secs_f64() * 1e3,
        proving.as_secs_f64() * 1e3,
        verifying.as_secs_f64() * 1e3,
        bytes.len(),
        peak.ri_interval_max_phys_footprint,
        peak.ri_lifetime_max_phys_footprint
    );
}

fn main() {
    elevate();
    let workers: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!(workers > 0);
    let preparing = Instant::now();
    rayon::ThreadPoolBuilder::new()
        .num_threads(workers)
        .start_handler(|_| elevate())
        .build_global()
        .unwrap();
    run(preparing, workers);
}

include!("case.rs");
