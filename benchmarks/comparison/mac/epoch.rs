use epoch_joinsplit::{
    composition::{RecoveryCircuit, RecoveryKey, build_qos_pool},
    r1cs::KernelCircuit,
    recovery::parse_public_words,
};

fn run(preparing: Instant, workers: usize) {
    let kernel = build_qos_pool(workers)
        .install(|| KernelCircuit::load("circuits/recovery.iwk"))
        .unwrap();
    assert_eq!(
        blake3::Hash::from_bytes(*kernel.digest()).to_hex().as_str(),
        include_str!("../fixtures/recovery/kernel.blake3").trim()
    );
    let public = parse_public_words(include_bytes!("../fixtures/recovery/public.bin")).unwrap();
    let private = include_bytes!("../fixtures/recovery/private.bin");
    let compiled = RecoveryCircuit::compile(kernel).unwrap();
    let key = RecoveryKey::new(&compiled, &[]).unwrap();
    let prover = key.prover(workers).unwrap();
    measure(
        preparing,
        || prover.prove_with_timings(&public, private).unwrap().0,
        |bytes| key.verify(&public, bytes).unwrap(),
    );
}
