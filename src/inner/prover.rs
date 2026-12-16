//! The masked inner prover in transcript order. Only the caller knows how
//! the pads and word coefficients map into a commitment.
use super::packets::PacketColumns;
use super::skip::{
    BLOCK_PACKETS, INNER_PKT_BITS, SKIP_LANES, eval_abc_coset_blocks, full_packet_point,
    is_in_skip_domain_s, scaled_outer_eq_table,
};
use super::sumcheck_abc::prove_sumcheck_abc;
use super::{
    FROB_ROUNDS, InnerChals, InnerCts, InnerNonces, InnerPads, InnerPowConfig, InnerProof,
    InnerProverOut, bit_target, skip_claim,
};
use crate::field::F128;
use crate::frobenius::algebra::{FrobTables, prove_frobenius_rounds};
use crate::frobenius::{PublicFunctional, prepare_frobenius};
use crate::r1cs::{CircuitLayout, WitnessView};
use crate::sumcheck::RoundPoly;
use crate::transcript::ProverChannel;

/// Reduce a satisfying witness to one word claim. Run inside the caller's Rayon pool.
/// Zero pads expose the unmasked transcript and are only suitable for algebraic checks.
pub fn prove_inner(
    circuit: &CircuitLayout,
    witness: WitnessView<'_>,
    pads: &InnerPads,
    pow: InnerPowConfig,
    ch: &mut impl ProverChannel,
) -> InnerProverOut {
    assert_eq!(pads.sumcheck.len(), circuit.packet_log as usize);
    let parallel = rayon::current_num_threads() > 1;
    let packet_log = circuit.packet_log as usize;
    let port_log = circuit.port_log as usize;
    assert!((INNER_PKT_BITS..=packet_log).contains(&port_log));
    let outer_bits = packet_log - INNER_PKT_BITS;
    let packets = PacketColumns::evaluate(circuit, witness);

    // Sample the high coordinates. The first seven are fixed by the field tower.
    let (init_nonce, y_outer) = ch.sample_vec_with_pow(pow.init_pow_bits, outer_bits);

    // Omit the first coset evaluation. The others determine it by parity.
    let coset64 = {
        let eq_outer = scaled_outer_eq_table(&y_outer);
        let blocks = packets.live.div_ceil(BLOCK_PACKETS);
        eval_abc_coset_blocks(packets.words(), &eq_outer[..blocks], parallel)
    };
    debug_assert_eq!(
        coset64.iter().fold(F128::ZERO, |acc, &v| acc.xor(v)),
        F128::ZERO,
        "honest AB ^ C skip polynomial must sum to 0 on Lambda"
    );

    let m_skip: [F128; SKIP_LANES - 1] = std::array::from_fn(|u| coset64[u + 1]);
    let ct_skip = std::array::from_fn(|u| m_skip[u].xor(pads.skip[u]));
    ch.observe_slice(&ct_skip);
    let (skip_nonce, z_skip) =
        ch.sample_filtered_with_pow(pow.skip_pow_bits, |z| !is_in_skip_domain_s(z));

    let (beta_lambda, lane_weights) = super::skip::coset63_weights_and_lanes(z_skip);
    let s0_honest = skip_claim(&beta_lambda, &m_skip);

    // Each quadratic round transmits only the linear and quadratic coefficients.
    let y_pkt = full_packet_point(&y_outer);

    let mut ct_sumcheck = Vec::with_capacity(packet_log);
    let mut sumcheck_nonces = Vec::with_capacity(packet_log);

    let observe_round = |r: usize, honest_poly: RoundPoly, y_r: F128| {
        let (p1, p2) = pads.sumcheck[r];
        let ct_poly = RoundPoly {
            g1: honest_poly.g1.xor(p1),
            g2: honest_poly.g2.xor(p2),
        };
        ch.observe_slice(&[ct_poly.g1, ct_poly.g2]);
        let (nonce_r, x_r) =
            ch.sample_filtered_with_pow(pow.sumcheck_pow_bits, |x| x != F128::ONE.xor(y_r));
        ct_sumcheck.push(ct_poly);
        sumcheck_nonces.push(nonce_r);
        x_r
    };
    let sc_out = prove_sumcheck_abc(
        packets,
        &lane_weights,
        &y_pkt,
        s0_honest,
        parallel,
        observe_round,
    );
    let ct_m_a = sc_out.m_a.xor(pads.m_a);
    let ct_m_b = sc_out.m_b.xor(pads.m_b);
    ch.observe_slice(&[ct_m_a, ct_m_b]);
    let (rlc_nonce, rlc_vec) = ch.sample_vec_with_pow(pow.rlc_pow_bits, 3);
    let (beta, gamma, delta) = (rlc_vec[0], rlc_vec[1], rlc_vec[2]);

    let v_bit_honest = bit_target(
        sc_out.m_a,
        sc_out.m_b,
        sc_out.s_final_honest,
        sc_out.e_m,
        beta,
        gamma,
    );
    let func = PublicFunctional {
        lane_weights,
        pkt_point: sc_out.x_sum.clone(),
        port_point: y_pkt[..port_log].to_vec(),
        beta,
        gamma: gamma.mul(sc_out.e_m),
        delta,
    };

    // Packet columns have been released. Transpose once for all seven challenges.
    let (u_init, prep) = prepare_frobenius(circuit, witness, &func, parallel);
    let ft = FrobTables::global();

    let mut ct_frob = [F128::ZERO; FROB_ROUNDS];
    let mut frob_nonces = [0u64; FROB_ROUNDS];

    let (rho, v_final_honest) = prove_frobenius_rounds(ft, &u_init, v_bit_honest, |i, t_honest| {
        let ct_i = t_honest.xor(pads.frob[i]);
        ch.observe(ct_i);
        let (nonce_i, rho_i) = ch.sample_with_pow(pow.frob_pow_bits);
        ct_frob[i] = ct_i;
        frob_nonces[i] = nonce_i;
        rho_i
    });

    let q_full = prep.finish(&rho, parallel);
    let cts = InnerCts {
        skip: ct_skip,
        sumcheck: ct_sumcheck,
        m_a: ct_m_a,
        m_b: ct_m_b,
        frob: ct_frob,
    };
    let nonces = InnerNonces {
        init_nonce,
        skip_nonce,
        sumcheck_nonces,
        rlc_nonce,
        frob_nonces,
    };
    let chals = InnerChals {
        y_outer,
        z_skip,
        x_sum: sc_out.x_sum,
        beta,
        gamma,
        delta,
        rho,
    };

    InnerProverOut {
        proof: InnerProof { cts, nonces },
        chals,
        q_full,
        v_final_honest,
    }
}
