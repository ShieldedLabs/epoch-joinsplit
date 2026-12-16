//! Transcript verification checks lengths, work tags and filtered challenges.
//! Algebraic replay then evaluates the claim on either ciphertexts or clear messages.
use super::skip::{
    INNER_PKT_BITS, SKIP_LANES, coset63_weights_and_lanes, full_packet_point, is_in_skip_domain_s,
};
use super::sumcheck_abc::sumcheck_suffix_weights;
use super::{
    FROB_ROUNDS, InnerChals, InnerCts, InnerError, InnerPowConfig, InnerProof, bit_target,
    skip_claim,
};
use crate::field::{F128, UnredAcc};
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

    let outer_bits = packet_log - INNER_PKT_BITS;
    let y_outer =
        ch.verify_and_sample_vec(proof.nonces.init_nonce, pow.init_pow_bits, outer_bits)?;

    ch.observe_slice(&proof.cts.skip);
    let z_skip =
        ch.verify_and_sample_filtered(proof.nonces.skip_nonce, pow.skip_pow_bits, |z| {
            !is_in_skip_domain_s(z)
        })?;

    let y_pkt = full_packet_point(&y_outer);
    let x_sum = verify_rounds(proof, pow, &y_pkt, ch)?;

    ch.observe_slice(&[proof.cts.m_a, proof.cts.m_b]);
    let rlc = ch.verify_and_sample_vec(proof.nonces.rlc_nonce, pow.rlc_pow_bits, 3)?;
    let (beta, gamma, delta) = (rlc[0], rlc[1], rlc[2]);

    let rho = verify_frobenius(proof, pow, ch)?;

    Ok(InnerChals {
        y_outer,
        z_skip,
        x_sum,
        beta,
        gamma,
        delta,
        rho,
    })
}

fn verify_rounds(
    proof: &InnerProof,
    pow: InnerPowConfig,
    y: &[F128],
    ch: &mut impl VerifierChannel,
) -> Result<Vec<F128>, InnerError> {
    let mut xs = Vec::with_capacity(y.len());
    let mut i = 0;
    while i < y.len() {
        let poly = &proof.cts.sumcheck[i];
        let nonce = proof.nonces.sumcheck_nonces[i];
        let avoid = F128::ONE.xor(y[i]);
        ch.observe_slice(&[poly.g1, poly.g2]);
        let x = ch.verify_and_sample_filtered(nonce, pow.sumcheck_pow_bits, |v| v != avoid)?;
        xs.push(x);
        i += 1;
    }
    Ok(xs)
}

fn verify_frobenius(
    proof: &InnerProof,
    pow: InnerPowConfig,
    ch: &mut impl VerifierChannel,
) -> Result<[F128; FROB_ROUNDS], InnerError> {
    let mut rho = [F128::ZERO; FROB_ROUNDS];
    let mut i = 0;
    while i < FROB_ROUNDS {
        let nonce = proof.nonces.frob_nonces[i];
        ch.observe(proof.cts.frob[i]);
        rho[i] = ch.verify_and_sample(nonce, pow.frob_pow_bits)?;
        i += 1;
    }
    Ok(rho)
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

pub(crate) fn copy_f128_slice(s: &[F128]) -> Vec<F128> {
    let mut out = Vec::with_capacity(s.len());
    out.extend_from_slice(s);
    out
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
    sum.mac(e_m, skip_claim(&skip_weights, &msgs.skip));
    let mut i = 0usize;
    while i < round_weights.len() {
        let (w1, w2) = round_weights[i];
        let round = &msgs.sumcheck[i];
        sum.mac(w1, round.g1);
        sum.mac(w2, round.g2);
        i += 1;
    }
    let v_bit = bit_target(
        msgs.m_a,
        msgs.m_b,
        sum.reduce(),
        e_m,
        chals.beta,
        chals.gamma,
    );
    let func = PublicFunctional {
        lane_weights,
        pkt_point: copy_f128_slice(&chals.x_sum),
        port_point: copy_f128_slice(&y_pkt[..port_log]),
        beta: chals.beta,
        gamma: chals.gamma.mul(e_m),
        delta: chals.delta,
    };
    let (target, square_weights) = replay_frobenius_target(v_bit, &chals.rho, &msgs.frob);
    InnerReplay {
        func,
        target,
        skip_weights,
        round_weights,
        square_weights,
    }
}
