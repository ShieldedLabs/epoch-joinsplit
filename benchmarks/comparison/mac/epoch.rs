use epoch_joinsplit::{
    composition::{RecoveryCircuit, RecoveryKey},
    r1cs::KernelCircuit,
    recovery::parse_public_words,
};

fn run(preparing: Instant, workers: usize) {
    // The platform driver configured the global pool before entering this case.
    rayon::scope(|_| {
        assert_eq!(rayon::current_num_threads(), workers);
        let kernel = KernelCircuit::load_recovery("circuits/recovery.bin").unwrap();
        assert_eq!(
            blake3::Hash::from_bytes(*kernel.digest()).to_hex().as_str(),
            include_str!("../fixtures/recovery/kernel.blake3").trim()
        );
        let public = parse_public_words(include_bytes!("../fixtures/recovery/public.bin")).unwrap();
        let private = include_bytes!("../fixtures/recovery/private.bin");
        let compiled = RecoveryCircuit::compile(kernel).unwrap();
        let key = RecoveryKey::new(&compiled, &[]).unwrap();
        measure(
            preparing,
            || key.prove_with_timings(&public, private).unwrap().0,
            |bytes| key.verify(&public, bytes).unwrap(),
        );
    });
}
