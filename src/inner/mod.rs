//! Algebraic inner reduction for packed binary constraints.
//!
//! Reduces packed binary R1CS satisfaction `R1csSatisfies(circuit, pub, W)` to a single
//! `F128`-linear word claim `<q(circuit, chals), W> == v_final(chals, cts \oplus pads)`:
//! The caller supplies explicit pads. The reduction owns its packet storage and
//! has no dependency on commitment layout, outer codes or response batching.

mod packets;
mod prover;
mod replay;
pub(crate) mod skip;
mod sumcheck_abc;

use crate::field::F128;
use crate::frobenius::PublicFunctional;
use crate::sumcheck::RoundPoly;
use crate::transcript::ChannelError;
pub use prover::prove_inner;
pub use replay::verify_inner_transcript;
pub(crate) use replay::{InnerReplay, replay_inner_algebraic};
use skip::SKIP_LANES;

/// Number of Frobenius switching rounds (`s = 64, 32, 16, 8, 4, 2, 1`).
pub const FROB_ROUNDS: usize = 7;

/// Per-round Proof-of-Work bit counts inside `Inner` (`0` = no grinding).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InnerPowConfig {
    pub init_pow_bits: u32,
    pub skip_pow_bits: u32,
    pub sumcheck_pow_bits: u32,
    pub rlc_pow_bits: u32,
    pub frob_pow_bits: u32,
}

impl InnerPowConfig {
    pub const NONE: Self = Self {
        init_pow_bits: 0,
        skip_pow_bits: 0,
        sumcheck_pow_bits: 0,
        rlc_pow_bits: 0,
        frob_pow_bits: 0,
    };

    /// Inner PoW schedule for the 128-bit target. Per-round terms are shown below.
    /// End-to-end certification also requires the initial challenge and outer-stage bounds.
    /// - `init` (`y_outer`): four tag bits cover up to 16 high packet coordinates.
    /// - `skip`: `126 / 2^128 * 2^-8 < 2^-129`
    /// - `sumcheck`: `2 / 2^128 * 2^-6 = 2^-133` per round
    /// - `rlc` & `frob`: `1 / 2^128 * 2^-4 = 2^-132` per round
    pub const TARGET_128: Self = Self {
        init_pow_bits: 4,
        skip_pow_bits: 8,
        sumcheck_pow_bits: 6,
        rlc_pow_bits: 4,
        frob_pow_bits: 4,
    };
}

/// Additive one-time pads (`72 + 2 * m` `F128` elements) masking every prover scalar in `Inner`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerPads {
    pub skip: [F128; SKIP_LANES - 1],
    pub sumcheck: Vec<(F128, F128)>,
    pub m_a: F128,
    pub m_b: F128,
    pub frob: [F128; FROB_ROUNDS],
}

impl InnerPads {
    pub fn zero(packet_log: usize) -> Self {
        Self {
            skip: [F128::ZERO; SKIP_LANES - 1],
            sumcheck: vec![(F128::ZERO, F128::ZERO); packet_log],
            m_a: F128::ZERO,
            m_b: F128::ZERO,
            frob: [F128::ZERO; FROB_ROUNDS],
        }
    }

    /// Deterministically expand a secret per-proof seed into inner transcript pads.
    pub fn from_seed(packet_log: usize, seed: &[u8; 32]) -> Self {
        let mut stream = crate::blinding::BlindingStream::inner(seed);
        Self {
            skip: std::array::from_fn(|_| stream.next_field()),
            sumcheck: (0..packet_log)
                .map(|_| (stream.next_field(), stream.next_field()))
                .collect(),
            m_a: stream.next_field(),
            m_b: stream.next_field(),
            frob: std::array::from_fn(|_| stream.next_field()),
        }
    }
}

/// Prover field messages (ciphertexts when OTP-masked) sent on the wire during `Inner`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerCts {
    pub skip: [F128; SKIP_LANES - 1],
    pub sumcheck: Vec<RoundPoly>,
    pub m_a: F128,
    pub m_b: F128,
    pub frob: [F128; FROB_ROUNDS],
}

impl InnerCts {
    /// Unmask `cts \oplus pads` (`OtpMask` wire recovery for tests and algebraic checks).
    pub fn unmask(&self, pads: &InnerPads) -> Self {
        assert_eq!(self.sumcheck.len(), pads.sumcheck.len());
        Self {
            skip: std::array::from_fn(|u| self.skip[u].xor(pads.skip[u])),
            sumcheck: self
                .sumcheck
                .iter()
                .zip(&pads.sumcheck)
                .map(|(rp, &(p1, p2))| RoundPoly {
                    g1: rp.g1.xor(p1),
                    g2: rp.g2.xor(p2),
                })
                .collect(),
            m_a: self.m_a.xor(pads.m_a),
            m_b: self.m_b.xor(pads.m_b),
            frob: std::array::from_fn(|i| self.frob[i].xor(pads.frob[i])),
        }
    }
}

/// PoW nonces emitted across all `Inner` turnarounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerNonces {
    pub init_nonce: u64,
    pub skip_nonce: u64,
    pub sumcheck_nonces: Vec<u64>,
    pub rlc_nonce: u64,
    pub frob_nonces: [u64; FROB_ROUNDS],
}

/// Public challenges squeezed during `Inner`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerChals {
    pub y_outer: Vec<F128>,
    pub z_skip: F128,
    pub x_sum: Vec<F128>,
    pub beta: F128,
    pub gamma: F128,
    pub delta: F128,
    pub rho: [F128; FROB_ROUNDS],
}

/// Complete serialized/in-memory `Inner` proof (`cts` + `nonces`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerProof {
    pub cts: InnerCts,
    pub nonces: InnerNonces,
}

/// Both sides borrow the same field messages that are serialized in the proof.
pub(crate) struct InnerWire<'a> {
    pub chals: &'a InnerChals,
    pub cts: &'a InnerCts,
}

impl InnerProof {
    pub(crate) fn wire<'a>(&'a self, chals: &'a InnerChals) -> InnerWire<'a> {
        InnerWire {
            chals,
            cts: &self.cts,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InnerError {
    Channel(ChannelError),
    LengthMismatch,
}

impl From<ChannelError> for InnerError {
    fn from(e: ChannelError) -> Self {
        Self::Channel(e)
    }
}

/// Output of `prove_inner`: proof, wire transcript, switched word weights `q[0..N_128]`,
/// and honest unmasked target `v_final_honest = <q, W>`.
pub struct InnerProverOut {
    pub proof: InnerProof,
    pub chals: InnerChals,
    pub(crate) q_full: crate::phase_buffer::PhaseBuffer<F128>,
    pub v_final_honest: F128,
}

impl InnerProverOut {
    pub fn coefficients(&self) -> &[F128] {
        &self.q_full
    }
}

/// The final sum is EQ * (A B + C). Recover EQ * C from the two
/// transmitted evaluations and use that same EQ factor on the C matrix.
fn bit_claim(
    [a, b]: [F128; 2],
    sum: F128,
    eq: F128,
    [beta, gamma, delta]: [F128; 3],
    lane_weights: [F128; SKIP_LANES],
    pkt_point: &[F128],
    port_point: &[F128],
) -> (F128, PublicFunctional) {
    let weighted_c = sum.xor(eq.mul(a.mul(b)));
    let target = a.xor(beta.mul(b)).xor(gamma.mul(weighted_c));
    let func = PublicFunctional {
        lane_weights,
        pkt_point: pkt_point.to_vec(),
        port_point: port_point.to_vec(),
        beta,
        gamma: gamma.mul(eq),
        delta,
    };
    (target, func)
}
