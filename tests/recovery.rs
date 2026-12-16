//! Audit the generated application away from the timed prover.
use epoch_joinsplit::{
    composition::{RecoveryCircuit, RecoveryKey, generate_setup},
    r1cs::{KernelCircuit, WitnessGenerator},
    recovery::parse_public_words,
};

#[test]
#[ignore = "generate the public curve tables and run lake exe export_recovery first"]
fn recovery_fixture() -> Result<(), String> {
    let kernel = KernelCircuit::load("circuits/recovery.iwk")?;
    assert_eq!(
        blake3::Hash::from_bytes(*kernel.digest()).to_hex().as_str(),
        include_str!("../fixtures/recovery/kernel.blake3").trim()
    );
    let public = parse_public_words(include_bytes!("../fixtures/recovery/public.bin"))?;
    let private = include_bytes!("../fixtures/recovery/private.bin");
    let circuit = kernel.layout();
    let mut dense = vec![0; circuit.num_words()];
    kernel.fill(&public, private, &mut dense)?;
    circuit.check_satisfies(&public, &dense)?;
    let mut changed = public.clone();
    changed[1] ^= 1;
    assert!(circuit.check_satisfies(&changed, &dense).is_err());
    let mut changed_sighash = public.clone();
    *changed_sighash.last_mut().unwrap() ^= 1;
    let setup_bytes = generate_setup()?;
    let kernel = RecoveryCircuit::compile(kernel)?;
    let key = RecoveryKey::new(&kernel, &setup_bytes)?;
    let prover = key.prover(4)?;
    let proof = prover.prove(&public, private)?;
    key.verify(&public, &proof)?;
    assert!(key.verify(&changed, &proof).is_err());
    assert!(key.verify(&changed_sighash, &proof).is_err());
    let other = prover.prove(&public, private)?;
    assert_ne!(proof, other);
    key.verify(&public, &other)
}
