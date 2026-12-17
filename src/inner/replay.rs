//! Transcript verification checks lengths, work tags and filtered challenges.
//! Algebraic replay then evaluates the claim on either ciphertexts or clear messages.
use super::skip::{
    INNER_PKT_BITS, SKIP_LANES, coset63_weights_and_lanes, full_packet_point, is_in_skip_domain_s,
};
use super::sumcheck_abc::sumcheck_suffix_weights;
use super::{FROB_ROUNDS, InnerChals, InnerCts, InnerError, InnerPowConfig, InnerProof, bit_claim};
use crate::field::{F128, UnredAcc, dot};
use crate::frobenius::PublicFunctional;
use crate::frobenius::algebra::replay_frobenius_target;
use crate::transcript::VerifierChannel;

/// Replay `InnerProof` against `ch` (checking every PoW tag and challenge filter `z_skip \notin S`,
/// `x_r != 1 \oplus y_r`), returning the transcript challenges.
pub fn verify_inner_transcript(
    packet_log: usize,
    proof: &InnerProof,
    pow: InnerPowConfig,
    ch: &mut impl VerifierChannel,
) -> Result<InnerChals, InnerError> {
    if packet_log < INNER_PKT_BITS
        || proof.cts.sumcheck.len() != packet_log
        || proof.nonces.sumcheck_nonces.len() != packet_log
    {
        return Err(InnerError::LengthMismatch);
    }

    let InnerProof { cts, nonces } = proof;
    let y_outer = ch.verify_and_sample_vec(
        nonces.init_nonce,
        pow.init_pow_bits,
        packet_log - INNER_PKT_BITS,
    )?;
    ch.observe_slice(&cts.skip);
    let z_skip = ch.verify_and_sample_filtered(nonces.skip_nonce, pow.skip_pow_bits, |z| {
        !is_in_skip_domain_s(z)
    })?;

    let mut x_sum = Vec::with_capacity(packet_log);
    for (i, y) in full_packet_point(&y_outer).into_iter().enumerate() {
        let poly = cts.sumcheck[i];
        let nonce = nonces.sumcheck_nonces[i];
        ch.observe_slice(&[poly.g1, poly.g2]);
        let x =
            ch.verify_and_sample_filtered(nonce, pow.sumcheck_pow_bits, |x| x != F128::ONE.xor(y))?;
        x_sum.push(x);
    }

    ch.observe_slice(&[cts.m_a, cts.m_b]);
    let rlc = ch.verify_and_sample_vec(nonces.rlc_nonce, pow.rlc_pow_bits, 3)?;
    let mut rho = [F128::ZERO; FROB_ROUNDS];
    for (i, r) in rho.iter_mut().enumerate() {
        ch.observe(cts.frob[i]);
        *r = ch.verify_and_sample(nonces.frob_nonces[i], pow.frob_pow_bits)?;
    }
    Ok(InnerChals {
        y_outer,
        z_skip,
        x_sum,
        beta: rlc[0],
        gamma: rlc[1],
        delta: rlc[2],
        rho,
    })
}

/// Algebraic replay also provides the message coefficients needed for pad removal.
/// Response batching and the placement of pads belong to composition.
pub(crate) struct InnerReplay {
    pub func: PublicFunctional,
    pub target: F128,
    pub skip_weights: [F128; SKIP_LANES - 1],
    pub round_weights: Vec<(F128, F128)>,
    pub square_weights: [F128; FROB_ROUNDS],
}

pub(crate) fn replay_inner_algebraic(
    port_log: usize,
    chals: &InnerChals,
    msgs: &InnerCts,
) -> InnerReplay {
    let (skip_weights, lane_weights) = coset63_weights_and_lanes(chals.z_skip);
    let y_pkt = full_packet_point(&chals.y_outer);
    let (e_m, round_weights) = sumcheck_suffix_weights(&y_pkt, &chals.x_sum);
    assert_eq!(round_weights.len(), msgs.sumcheck.len());
    let mut sum = UnredAcc::default();
    sum.mac(e_m, dot(&skip_weights, &msgs.skip));
    for (&(w1, w2), round) in round_weights.iter().zip(&msgs.sumcheck) {
        sum.mac(w1, round.g1);
        sum.mac(w2, round.g2);
    }
    let (v_bit, func) = bit_claim(
        [msgs.m_a, msgs.m_b],
        sum.reduce(),
        e_m,
        [chals.beta, chals.gamma, chals.delta],
        lane_weights,
        &chals.x_sum,
        &y_pkt[..port_log],
    );
    let (target, square_weights) = replay_frobenius_target(v_bit, &chals.rho, &msgs.frob);
    InnerReplay {
        func,
        target,
        skip_weights,
        round_weights,
        square_weights,
    }
}
