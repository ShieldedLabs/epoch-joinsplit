//! Prove and verify one public test transaction after running `./check prepare`.
use epoch_joinsplit::{
    composition::{RecoveryCircuit, RecoveryKey},
    r1cs::KernelCircuit,
    recovery::parse_public_words,
};

fn main() -> Result<(), String> {
    // Prepare once. The same key can serve many transactions.
    let kernel = KernelCircuit::load_recovery("circuits/recovery.bin")
        .map_err(|e| format!("Could not load the circuit ({e}). Run ./check prepare first."))?;
    let circuit = RecoveryCircuit::compile(kernel)?;
    let key = RecoveryKey::new(&circuit);

    // The fixture spends 9 + 5, creates 7 + 6, and releases 1.
    // Its spending key is public. Never use it for real funds.
    let public = parse_public_words(include_bytes!("../fixtures/recovery/public.bin"))?;
    let private = include_bytes!("../fixtures/recovery/private.bin");
    let proof = key.prover(8)?.prove(&public, private)?;

    // Verification needs only the public statement and the proof.
    key.verify(&public, &proof)?;
    println!("Verified Recovery JoinSplit ({} proof bytes)", proof.len());
    Ok(())
}
