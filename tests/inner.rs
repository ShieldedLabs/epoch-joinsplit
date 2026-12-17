//! Regression checks for the inner proof alone, independent of outer parameters.
use epoch_joinsplit::{
    inner::{
        InnerError, InnerPads, InnerPowConfig, InnerProof, prove_inner, verify_inner_transcript,
    },
    r1cs::{CircuitLayout, KernelCircuit, WitnessGenerator, WitnessView, pack_witness_f128},
    transcript::{ChainedChannel, ChannelError},
};

#[test]
fn inner_transcript_and_word_claim_are_stable() -> Result<(), String> {
    let kernel = KernelCircuit::load("tests/fixtures/batch.iwk")?;
    let c = kernel.layout();
    let public = [1, 0x1212121212121212];
    let private = [0x56u8; 8].into_iter().chain([0x9b; 8]).collect::<Vec<_>>();
    let mut dense = vec![0; c.num_words()];
    kernel.fill(&public, &private, &mut dense)?;
    let dense = pack_witness_f128(&dense);
    let m = c.packet_log as usize;
    let pads = InnerPads::from_seed(m, &[43; 32]);
    let channel = || ChainedChannel::new([96; 32]);
    let prove = |c: &CircuitLayout, threads| {
        let view = WitnessView::dense(&dense);
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap();
        let mut ch = channel();
        let inner = pool.install(|| prove_inner(c, view, &pads, InnerPowConfig::NONE, &mut ch));
        (inner, ch.state())
    };
    let (inner, state) = prove(c, 1);
    let (other, other_state) = prove(c, 4);
    assert_eq!(state, other_state);
    assert_eq!(inner.proof, other.proof);
    assert_eq!(inner.chals, other.chals);
    assert_eq!(inner.coefficients(), other.coefficients());
    assert_eq!(inner.v_final_honest, other.v_final_honest);

    // A group without invocations contributes neither witness values nor coefficients.
    let mut extended = c.clone();
    let mut empty = c.groups[0];
    empty.invocations = 0;
    extended.groups.push(empty);
    let (with_empty, empty_state) = prove(&extended, 4);
    assert_eq!(state, empty_state);
    assert_eq!(inner.coefficients(), with_empty.coefficients());

    // Fixed before the cleanup. Bind the entire transcript and the resulting
    // word claim so simultaneous prover and verifier changes cannot hide drift.
    let mut fingerprint = blake3::Hasher::new();
    fingerprint.update(&state);
    for value in inner.coefficients().iter().chain([&inner.v_final_honest]) {
        fingerprint.update(&value.lo().to_le_bytes());
        fingerprint.update(&value.hi().to_le_bytes());
    }
    assert_eq!(
        fingerprint.finalize().to_hex().as_str(),
        "f814115093644ff7345f0fe75f7b45be46e625e0bf80ac502b7904397315ffa9"
    );

    let verify = |proof: &InnerProof| {
        let mut ch = channel();
        let challenges = verify_inner_transcript(m, proof, InnerPowConfig::NONE, &mut ch)?;
        Ok((challenges, ch.state()))
    };
    assert_eq!(verify(&inner.proof), Ok((inner.chals, state)));
    // With grinding disabled, a nonzero nonce must be rejected at every draw.
    let rejected = Err(InnerError::Channel(ChannelError::NonZeroNonceWithoutPow));
    for i in 0..m {
        let mut malformed = inner.proof.clone();
        malformed.nonces.sumcheck_nonces[i] = 1;
        assert_eq!(verify(&malformed), rejected);
    }
    for i in 0..inner.proof.nonces.frob_nonces.len() {
        let mut malformed = inner.proof.clone();
        malformed.nonces.frob_nonces[i] = 1;
        assert_eq!(verify(&malformed), rejected);
    }
    let mut malformed = inner.proof.clone();
    malformed.nonces.sumcheck_nonces.pop();
    assert_eq!(verify(&malformed), Err(InnerError::LengthMismatch));
    let mut malformed = inner.proof;
    malformed.cts.sumcheck.pop();
    assert_eq!(verify(&malformed), Err(InnerError::LengthMismatch));
    Ok(())
}
