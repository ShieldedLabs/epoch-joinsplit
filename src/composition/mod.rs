//! Recovery JoinSplit with the Reed–Solomon outer proof.
pub(crate) mod bridge;
mod layout;
mod recovery;
mod wire;
pub(crate) use bridge::Responses;
pub(crate) use layout::CompositionLayout;

pub use recovery::{
    MAGIC, MAX_PROOF_BYTES, RecoveryCircuit, RecoveryKey, RecoveryProver, domain_from_setup,
    generate_setup,
};
/// Phase-by-phase wall-clock breakdown (in milliseconds) for `prove_with_timings`.
#[derive(Clone, Copy, Debug, Default)]
pub struct ProofTimings {
    pub witness_ms: f64,
    pub inner_bridge_ms: f64,
    pub outer_ms: f64,
    pub total_ms: f64,
}
#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn pthread_set_qos_class_self_np(qos_class: u32, relative_priority: i32) -> i32;
}

/// Request `QOS_CLASS_USER_INTERACTIVE` (`0x21`) on macOS so Apple Silicon schedules prover and
/// benchmark threads on P-cores instead of E-cores (no-op on non-macOS targets).
#[inline]
pub fn elevate_current_thread_qos() {
    #[cfg(target_os = "macos")]
    unsafe {
        let _ = pthread_set_qos_class_self_np(0x21, 0);
    }
}

/// Build a Rayon `ThreadPool` whose workers elevate to P-core QoS on macOS.
pub fn build_qos_pool(num_threads: usize) -> rayon::ThreadPool {
    rayon::ThreadPoolBuilder::new()
        .num_threads(num_threads.max(1))
        .start_handler(|_| elevate_current_thread_qos())
        .build()
        .expect("build Rayon ThreadPool")
}
