//! Linearize the one terminal product and the seven Frobenius pad squares.
//! The initial commitment binds r, s and C = r² + sB together with the pads.
//! The separate challenge draws keep both proof layers oblivious to this reduction.
use super::CompositionLayout;
use crate::blinding::BlindingStream;
use crate::codec::WireReader;
use crate::field::{F128, UnredAcc, dot};
use crate::frobenius::PublicFunctional;
use crate::frobenius::algebra::frob_inv_direct;
use crate::inner::skip::SKIP_LANES;
use crate::inner::{
    FROB_ROUNDS, InnerChals, InnerCts, InnerPads, InnerReplay, InnerWire, replay_inner_algebraic,
};
use crate::outer::exchange::{channel_error_msg, read_and_draw_bounded, read_and_observe_field};
use crate::outer::layout::draw_mask_weights;
use crate::outer::{FoldedClaim, LinearClaim, MASK_BITS, MaskSchedule};
use crate::r1cs::CircuitLayout;
use crate::transcript::{ProverChannel, VerifierChannel};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Responses {
    pub x: F128,
    pub y: F128,
}

pub(super) struct Helpers {
    r: F128,
    s: F128,
}
impl Helpers {
    pub(super) fn commit(
        seed: &[u8; 32],
        layout: &CompositionLayout,
        pads: &InnerPads,
        word: &mut [F128],
    ) -> Self {
        let mut rng = BlindingStream::helpers(seed);
        let r = rng.next_field();
        let s = rng.next_field();
        let c = r.sq().xor(s.mul(pads.m_b));
        for (i, v) in layout.helpers.into_iter().zip([r, s, c]) {
            word[i] = v;
        }
        Self { r, s }
    }
    fn respond(self, pads: &InnerPads, p: &Expansion, u: F128) -> Option<Responses> {
        if u == F128::ZERO {
            return None;
        }
        Some(Responses {
            x: dot(&p.roots, &pads.frob).xor(u.mul(self.r)),
            y: p.lambda.mul(pads.m_a).xor(u.sq().mul(self.s)),
        })
    }
}

pub(crate) struct Expansion {
    pub func: PublicFunctional,
    pub rho: [F128; FROB_ROUNDS],
    pub lambda: F128,
    pub roots: [F128; FROB_ROUNDS],
    pub target: F128,
    pub l_skip: [F128; SKIP_LANES - 1],
    pub l_sumcheck: Vec<(F128, F128)>,
    pub l_a: F128,
    pub l_b: F128,
}

pub(crate) fn expand(port_log: usize, chals: &InnerChals, cts: &InnerCts) -> Expansion {
    let InnerReplay {
        func,
        target,
        skip_weights,
        round_weights,
        square_weights,
    } = replay_inner_algebraic(port_log, chals, cts);
    let gamma_em = func.gamma;
    let mut l_skip = [F128::ZERO; SKIP_LANES - 1];
    let mut i = 0usize;
    while i < SKIP_LANES - 1 {
        l_skip[i] = gamma_em.mul(skip_weights[i]);
        i += 1;
    }
    let mut l_sumcheck = Vec::with_capacity(round_weights.len());
    let mut i = 0usize;
    while i < round_weights.len() {
        let (w1, w2) = round_weights[i];
        l_sumcheck.push((chals.gamma.mul(w1), chals.gamma.mul(w2)));
        i += 1;
    }

    let l_a = F128::ONE.xor(gamma_em.mul(cts.m_b));
    let l_b = chals.beta.xor(gamma_em.mul(cts.m_a));
    let mut roots = [F128::ZERO; FROB_ROUNDS];
    let mut i = 0usize;
    while i < FROB_ROUNDS {
        roots[i] = frob_inv_direct(square_weights[i], 1);
        i += 1;
    }
    Expansion {
        func,
        rho: chals.rho,
        lambda: gamma_em,
        roots,
        target,
        l_skip,
        l_sumcheck,
        l_a,
        l_b,
    }
}

#[inline]
fn folded_at(h: &[F128], eq: &[F128], e: usize, mask: usize, addr: usize) -> F128 {
    h[addr >> e].mul(eq[addr & mask])
}

/// A and B already have linear coefficients. Add the corrections to them.
/// The seven P coefficients likewise retain their original rho terms.
pub(crate) struct Batched {
    pub base: Expansion,
    pub u: F128,
    pub responses: Responses,
    pub a: F128,
    pub d: F128,
}
impl Batched {
    pub(crate) fn target(&self) -> F128 {
        let Responses { x, y } = self.responses;
        self.base
            .target
            .xor(x.sq())
            .xor(self.a.mul(x))
            .xor(self.d.mul(y))
    }
    pub(crate) fn eval_pads_and_helpers(
        &self,
        layout: &CompositionLayout,
        h: &[F128],
        eq: &[F128],
    ) -> F128 {
        let e = layout.log_block_size;
        let mask = (1usize << e) - 1;
        let mut sum = UnredAcc::default();
        let p = &self.base;
        let v = self.u.sq();
        sum.mac(
            p.l_a.xor(self.d.mul(p.lambda)),
            folded_at(h, eq, e, mask, layout.addr_pad_a),
        );
        sum.mac(
            p.l_b.xor(self.responses.y),
            folded_at(h, eq, e, mask, layout.addr_pad_b),
        );
        let mut i = 0usize;
        while i < FROB_ROUNDS {
            sum.mac(
                p.rho[i].xor(self.a.mul(p.roots[i])),
                folded_at(h, eq, e, mask, layout.addr_pad_frob[i]),
            );
            i += 1;
        }
        let hw = [self.a.mul(self.u), self.d.mul(v), v];
        let mut i = 0usize;
        while i < 3 {
            sum.mac(hw[i], folded_at(h, eq, e, mask, layout.helpers[i]));
            i += 1;
        }
        let mut i = 0usize;
        while i < SKIP_LANES - 1 {
            sum.mac(
                p.l_skip[i],
                folded_at(h, eq, e, mask, layout.addr_pad_skip[i]),
            );
            i += 1;
        }
        assert_eq!(layout.addr_pad_sumcheck.len(), p.l_sumcheck.len());
        let mut i = 0usize;
        while i < layout.addr_pad_sumcheck.len() {
            let (a1, a2) = layout.addr_pad_sumcheck[i];
            let (w1, w2) = p.l_sumcheck[i];
            sum.mac(w1, folded_at(h, eq, e, mask, a1));
            sum.mac(w2, folded_at(h, eq, e, mask, a2));
            i += 1;
        }
        sum.reduce()
    }
    fn visit(&self, layout: &CompositionLayout, mut emit: impl FnMut(usize, F128)) {
        let p = &self.base;
        let v = self.u.sq();
        emit(layout.addr_pad_a, p.l_a.xor(self.d.mul(p.lambda)));
        emit(layout.addr_pad_b, p.l_b.xor(self.responses.y));
        for i in 0..FROB_ROUNDS {
            emit(
                layout.addr_pad_frob[i],
                p.rho[i].xor(self.a.mul(p.roots[i])),
            );
        }
        for (addr, weight) in layout
            .helpers
            .into_iter()
            .zip([self.a.mul(self.u), self.d.mul(v), v])
        {
            emit(addr, weight);
        }
        for (&i, &weight) in layout.addr_pad_skip.iter().zip(&p.l_skip) {
            emit(i, weight);
        }
        for (&(i, j), &(x, y)) in layout.addr_pad_sumcheck.iter().zip(&p.l_sumcheck) {
            emit(i, x);
            emit(j, y);
        }
    }
}

pub(super) fn prove(
    circuit: &CircuitLayout,
    layout: &CompositionLayout,
    public: &[F128],
    wire: &InnerWire<'_>,
    mut q: crate::phase_buffer::PhaseBuffer<F128>,
    pads: &InnerPads,
    helpers: Helpers,
    ch: &mut impl ProverChannel,
) -> Result<(LinearClaim, Responses), String> {
    let base = expand(circuit.port_log as usize, wire.chals, wire.cts);
    let (_, u) = ch.sample_with_pow(0);
    let responses = helpers
        .respond(pads, &base, u)
        .ok_or("zero response challenge")?;
    ch.observe_slice(&[responses.x, responses.y]);
    let (_, mix) = ch.sample_vec_with_pow(0, 2);
    let batch = Batched {
        base,
        u,
        responses,
        a: mix[0],
        d: mix[1],
    };
    // The public prefix shares indices with outer masks. Remove its
    // contribution before the outer protocol installs the mask equation.
    debug_assert_eq!(2 * public.len(), circuit.public_words);
    let prefix = &mut q[..public.len()];
    let v_pub = dot(public, prefix);
    prefix.fill(F128::ZERO);
    batch.visit(layout, |i, t| q[i] = q[i].xor(t));
    Ok((
        LinearClaim {
            q,
            target: batch.target().xor(v_pub),
        },
        responses,
    ))
}

pub(crate) fn verify_batch(
    port_log: usize,
    chals: &InnerChals,
    cts: &InnerCts,
    responses: &Responses,
    ch: &mut impl VerifierChannel,
) -> Result<Batched, &'static str> {
    let base = expand(port_log, chals, cts);
    let u = match ch.verify_and_sample(0, 0) {
        Ok(u) => u,
        Err(_) => return Err("bridge: response challenge"),
    };
    if u == F128::ZERO {
        return Err("bridge: zero response challenge");
    }
    ch.observe_slice(&[responses.x, responses.y]);
    let mix = match ch.verify_and_sample_vec(0, 0, 2) {
        Ok(m) => m,
        Err(_) => return Err("bridge: mixing coefficients"),
    };
    Ok(Batched {
        base,
        u,
        responses: *responses,
        a: mix[0],
        d: mix[1],
    })
}

pub(crate) struct VerifiedCrossing {
    pub batch: Batched,
    pub mask_weights: Vec<F128>,
    #[allow(dead_code)]
    pub mu: F128,
    pub alpha: F128,
    pub target: F128,
}

pub(crate) fn verify_crossing(
    port_log: usize,
    masks: &MaskSchedule,
    chals: &InnerChals,
    cts: &InnerCts,
    responses: &Responses,
    reader: &mut WireReader<'_>,
    ch: &mut impl VerifierChannel,
) -> Result<VerifiedCrossing, &'static str> {
    let batch = verify_batch(port_log, chals, cts, responses, ch)?;
    let mask_weights = match draw_mask_weights(masks, ch) {
        Ok(w) => w,
        Err(e) => return Err(channel_error_msg(e)),
    };
    let mu = read_and_observe_field(reader, ch)?;
    let alpha_vec = read_and_draw_bounded(reader, ch, MASK_BITS, 1, 2, 1u64 << 16)?;
    let alpha = alpha_vec[0];
    if alpha == F128::ZERO {
        return Err("zero mask coefficient");
    }
    let target = batch.target().xor(mu.mul(alpha));
    Ok(VerifiedCrossing {
        batch,
        mask_weights,
        mu,
        alpha,
        target,
    })
}

pub(crate) fn eval_circuit_terminal(
    circuit: &CircuitLayout,
    log_block_size: usize,
    public: &[F128],
    func: &crate::frobenius::PublicFunctional,
    rho: &[F128; 7],
    h: &[F128],
    eq: &[F128],
) -> F128 {
    let e = log_block_size;
    let mask = (1 << e) - 1;
    crate::frobenius::evaluate::contract(circuit, func, rho, |m| {
        if m < public.len() {
            eq[mask].mul(public[m])
        } else {
            folded_at(h, eq, e, mask, m)
        }
    })
}

pub(crate) fn eval_linear_terminal(
    circuit: &CircuitLayout,
    layout: &CompositionLayout,
    public: &[F128],
    batch: &Batched,
    h: &[F128],
    eq: &[F128],
) -> F128 {
    let sum = batch.eval_pads_and_helpers(layout, h, eq);
    // The public offset picks up the product of all fold challenges.
    let term = eval_circuit_terminal(
        circuit,
        layout.log_block_size,
        public,
        &batch.base.func,
        &batch.base.rho,
        h,
        eq,
    );
    sum.xor(term)
}

#[allow(dead_code)]
pub(crate) fn finish_folded_claim<'a>(
    circuit: &'a CircuitLayout,
    layout: &'a CompositionLayout,
    public: &'a [F128],
    batch: Batched,
) -> FoldedClaim<'a> {
    let target = batch.target();
    let eval_linear_terminal = Box::new(move |h: &[F128], eq: &[F128]| {
        eval_linear_terminal(circuit, layout, public, &batch, h, eq)
    });
    FoldedClaim {
        eval_linear_terminal,
        target,
    }
}

#[allow(dead_code)]
pub(super) fn verify<'a>(
    circuit: &'a CircuitLayout,
    layout: &'a CompositionLayout,
    public: &'a [F128],
    wire: &InnerWire<'_>,
    responses: &Responses,
    ch: &mut impl VerifierChannel,
) -> Result<FoldedClaim<'a>, &'static str> {
    let batch = verify_batch(
        circuit.port_log as usize,
        wire.chals,
        wire.cts,
        responses,
        ch,
    )?;
    Ok(finish_folded_claim(circuit, layout, public, batch))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        inner::{InnerPowConfig, prove_inner},
        outer::{self, MaskSchedule},
        r1cs::{KernelCircuit, WitnessView, pack_witness_f128, witness::write_private},
        transcript::ChainedChannel,
    };

    #[test]
    #[ignore = "needs the pinned circuits/recovery.iwk"]
    fn masked_batch_agrees_with_unmasked_inner() -> Result<(), String> {
        check_batch(MaskSchedule::build(outer::WORD_LOG, &outer::mask_specs())?)
    }

    fn check_batch(schedule: MaskSchedule) -> Result<(), String> {
        let kernel = KernelCircuit::load("circuits/recovery.iwk")?;
        let mut circuit = kernel.into_layout();
        let layout = CompositionLayout::compile(&mut circuit, &schedule)?;
        let c = &circuit;
        let public = crate::recovery::parse_public_words(include_bytes!(
            "../../fixtures/recovery/public.bin"
        ))?;
        let private = include_bytes!("../../fixtures/recovery/private.bin");
        let seed = [43; 32];
        let pads = InnerPads::from_seed(c.packet_log as usize, &seed);
        let mut word = vec![F128::ZERO; schedule.word_len()];
        schedule.fill_masks_from_seed(&mut word, &seed);
        write_private(c, &public, private, F128::words_mut(&mut word))?;
        layout.write_inner_pads(&pads, &mut word);
        let helpers = Helpers::commit(&seed, &layout, &pads, &mut word);
        for i in layout.helpers {
            assert!(!schedule.is_marked(i));
        }
        let [r, s, binding] = layout.helpers.map(|i| word[i]);
        assert_eq!(binding, r.sq().xor(s.mul(pads.m_b)));
        let mut ch = ChainedChannel::new([96; 32]);
        let prefix = pack_witness_f128(&public);
        let witness = WitnessView::committed(&word, &prefix);
        let inner = prove_inner(c, witness, &pads, InnerPowConfig::NONE, &mut ch);
        let wire = inner.proof.wire(&inner.chals);
        let q = inner.q_full;
        let target = inner.v_final_honest;
        let clear =
            replay_inner_algebraic(c.port_log as usize, wire.chals, &wire.cts.unmask(&pads));
        assert_eq!(clear.target, target);
        let mut dot = UnredAcc::default();
        for (i, &coeff) in q.iter().enumerate() {
            dot.mac(witness.pair(i), coeff);
        }
        assert_eq!(dot.reduce(), target);
        let base = expand(c.port_log as usize, wire.chals, wire.cts);
        assert_eq!(base.roots.map(|v| v.sq()), clear.square_weights);
        assert!(Helpers { r, s }.respond(&pads, &base, F128::ZERO).is_none());
        let (claim, _) = prove(c, &layout, &prefix, &wire, q, &pads, helpers, &mut ch)?;
        for i in schedule.marked_addresses() {
            assert_eq!(
                claim.q[i],
                F128::ZERO,
                "application coefficient at mask {i}"
            );
        }
        let mut masked = UnredAcc::default();
        for (&w, &v) in word.iter().zip(claim.q.iter()) {
            masked.mac(w, v);
        }
        assert_eq!(masked.reduce(), claim.target);
        Ok(())
    }
}
