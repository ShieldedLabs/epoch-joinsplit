//! The only order of moves. A stage opens its original word after committing
//! the next word and binding all of the next entry answers.
use super::{
    Key, LINK_BITS, MASK_BITS, TERMINAL,
    claim::{Application, Running, eval_outer_terminal_terms},
    encoder::{Commitment, Encoder},
    exchange::{Exchange, Wire},
    probes::{self, Anchors, Evaluation, dot},
    terminal,
};
use crate::{
    F128,
    codec::WireReader,
    commitment::{
        Blake3Merkle, MerkleHasher,
        merkle::{Digest, check_sorted_positions},
    },
    compression::CompressionOracle,
    eq::{eq_table, eq_table_boolean},
    outer::layout::MaskWeights,
    phase_buffer::PhaseBuffer,
    sumcheck::fold_layer_into,
    transcript::{ChainedChannel, OracleChannel},
};

struct Entry {
    root: Digest,
    anchors: Anchors,
    local: Option<(PhaseBuffer<F128>, Commitment)>,
}

impl Entry {
    fn bind(
        io: &mut Exchange<'_>,
        code: &Encoder,
        word: Option<PhaseBuffer<F128>>,
    ) -> Result<Self, String> {
        let local = word.map(|w| {
            let c = code.commit(&w);
            (w, c)
        });
        let root = io.digest(local.as_ref().map(|(_, c)| c.root()))?;
        let anchors = Anchors::enter(io, code.shape, local.as_ref().map(|(w, _)| &w[..]))?;
        Ok(Self {
            root,
            anchors,
            local,
        })
    }

    fn word(&self) -> Option<&[F128]> {
        self.local.as_ref().map(|(v, _)| &v[..])
    }

    // The original table remains available for sparse Merkle opening.
    fn reduce(
        &mut self,
        io: &mut Exchange<'_>,
        code: &Encoder,
        claim: &mut Running<'_>,
        masks: &super::MaskSchedule,
    ) -> Result<Exit, String> {
        let s = code.shape;
        let mut folded = None;
        let mut challenges = Vec::with_capacity(s.fresh.len());
        for (i, &z) in s.fresh.iter().enumerate() {
            let word = folded.as_deref().or_else(|| self.word());
            let poly = io.fields(2, word.map(|w| claim.polynomial(w)))?;
            let slopes = io.fields(s.anchors, self.anchors.slopes())?;
            let points = io.points(z, s.dim() - 1 - i);
            let pairs = io.fields(2 * z, word.map(|w| probes::endpoints(w, &points)))?;
            let last = i + 1 == s.fresh.len();
            let coins = io.fold_coins(s, if last { 1 } else { 1 + z })?;
            let r = coins[0];
            if r == F128::ONE {
                return Err("singular leaf projection".into());
            }

            claim.record(masks, &self.anchors.live, &points, r, s.width() >> (i + 1))?;
            challenges.push(r);
            self.anchors.project(r, &slopes);
            claim.fold(&poly, r);
            if let Some(v) = &mut folded {
                super::fold(v, r);
            } else if let Some(w) = self.word() {
                let mut dst = PhaseBuffer::zeroed_field(w.len() / 2);
                fold_layer_into(w, &mut dst, r, true);
                folded = Some(dst);
            }
            let fresh = probes::fresh(points, &pairs, r);
            if last {
                // Nothing at exit is retired under the final fold nonce.
                let mut pending = std::mem::take(&mut self.anchors.live);
                pending.extend(fresh);
                return Ok(Exit {
                    folded,
                    pending,
                    challenges,
                });
            }
            claim.mix(fresh, &coins[1..]);
        }
        unreachable!("all stages fold")
    }

    fn open(
        self,
        io: &mut Exchange<'_>,
        code: &Encoder,
        folds: &[F128],
        terminal: Option<&[F128]>,
    ) -> Result<(Vec<usize>, Vec<F128>), String> {
        let s = code.shape;
        let width = s.width();
        let positions = io.positions(s)?;
        if matches!(io.wire, Wire::Read(_))
            && (positions.len() != s.queries || !check_sorted_positions(s.log_n, &positions))
        {
            return Err("invalid outer query positions".into());
        }
        let opened = self.local.map(|(w, c)| c.open(code, &w, &positions));
        let values = if let Some(h) = terminal {
            positions
                .iter()
                .map(|&i| code.terminal_value(h, i))
                .collect()
        } else {
            let local = opened.as_ref().map(|(leaves, _)| {
                let eq = eq_table(folds);
                leaves
                    .chunks_exact(width)
                    .map(|leaf| dot(leaf, &eq))
                    .collect()
            });
            io.fields(s.queries, local)?
        };
        let fronts = io.fields(
            (width - 1) * s.queries,
            opened.as_ref().map(|(leaves, _)| {
                leaves
                    .chunks_exact(width)
                    .flat_map(|v| v[1..].iter().copied())
                    .collect()
            }),
        )?;
        match (opened, &mut io.wire) {
            (Some((_, path)), Wire::Write(_)) => {
                for d in path {
                    io.digest(Some(d))?;
                }
            }
            (None, Wire::Read(reader)) => {
                let mut nodes = vec![(0, [0; 32]); s.queries];
                let siblings = super::opening::authenticate(
                    folds,
                    &positions,
                    &values,
                    &fronts,
                    &mut [F128::ZERO; 32][..width],
                    &mut nodes,
                    s.log_n,
                    reader.digest_window(),
                    reader,
                    |i, leaf| Blake3Merkle::hash_leaf(code.id, i as u64, leaf),
                    Blake3Merkle::hash_parent,
                    |d| *d == self.root,
                )
                .ok_or("outer authentication failed")?;
                for d in siblings {
                    io.channel.observe_digest(d);
                }
            }
            _ => unreachable!("opening role must match the wire"),
        }
        Ok((positions, values))
    }
}

struct Exit {
    folded: Option<PhaseBuffer<F128>>,
    pending: Vec<Evaluation>,
    challenges: Vec<F128>,
}

pub(crate) struct VerifiedEntry {
    pub root: Digest,
    pub anchors: Vec<Evaluation>,
}

pub(crate) struct VerifiedExit {
    pub pending: Vec<Evaluation>,
    pub challenges: Vec<F128>,
}

pub(crate) struct LinkRecord {
    pub stage_idx: usize,
    pub positions: Vec<usize>,
    pub weights: Vec<F128>,
    pub depth: usize,
}

pub(crate) struct VerifiedOuterStages {
    pub target: F128,
    pub folds: Vec<F128>,
    pub probes: Vec<(Evaluation, F128)>,
    pub links: Vec<LinkRecord>,
    pub h: Vec<F128>,
}

pub(crate) fn mix_evaluations(
    target: &mut F128,
    probes: &mut Vec<(Evaluation, F128)>,
    eqs: &[Evaluation],
    weights: &[F128],
) {
    let mut j = 0usize;
    while j < eqs.len() {
        let w = weights[j];
        *target = target.xor(w.mul(eqs[j].value));
        probes.push((
            Evaluation {
                point: crate::inner::copy_f128_slice(&eqs[j].point),
                value: eqs[j].value,
            },
            w,
        ));
        j += 1;
    }
}

pub(crate) fn append_evaluations(dst: &mut Vec<Evaluation>, src: &[Evaluation]) {
    let mut k = 0usize;
    while k < src.len() {
        dst.push(Evaluation {
            point: crate::inner::copy_f128_slice(&src[k].point),
            value: src[k].value,
        });
        k += 1;
    }
}

pub(crate) fn verify_bind_entry<O: CompressionOracle>(
    reader: &mut WireReader<'_>,
    channel: &mut OracleChannel<O>,
    anchors_count: usize,
    dim: usize,
) -> Result<VerifiedEntry, &'static str> {
    let root = reader.read_digest()?;
    channel.observe_digest(&root);
    let points = super::exchange::sample_points(channel, anchors_count, dim)?;
    let values = super::exchange::read_and_observe_fields(reader, channel, anchors_count)?;
    let anchors = probes::build_evaluations(&points, &values);
    Ok(VerifiedEntry { root, anchors })
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_reduce_round<O: CompressionOracle>(
    reader: &mut WireReader<'_>,
    channel: &mut OracleChannel<O>,
    anchors_count: usize,
    z: usize,
    point_dim: usize,
    fold_bits: u32,
    fold_bound: u64,
    last: bool,
    anchors: &mut [Evaluation],
    target: &mut F128,
    folds: &mut Vec<F128>,
    probes: &mut Vec<(Evaluation, F128)>,
) -> Result<(F128, Vec<Evaluation>), &'static str> {
    let header = super::exchange::read_and_observe_fields(reader, channel, 2 + anchors_count)?;
    let poly0 = header[0];
    let poly1 = header[1];
    let slopes = &header[2..];
    let points = super::exchange::sample_points(channel, z, point_dim)?;
    let pairs = super::exchange::read_and_observe_fields(reader, channel, 2 * z)?;
    let coin_count = if last { 1 } else { 1 + z };
    let coins = super::exchange::read_and_draw_bounded(
        reader, channel, fold_bits, coin_count, 4, fold_bound,
    )?;
    let r = coins[0];
    if r == F128::ONE {
        return Err("singular leaf projection");
    }
    probes::project_evaluations(anchors, r, slopes);
    *target = crate::sumcheck::evaluate_linear_round(*target, poly0, poly1, r);
    folds.push(r);
    let fresh = probes::fresh_evaluations(&points, &pairs, r);
    if !last {
        mix_evaluations(target, probes, &fresh, &coins[1..]);
    }
    Ok((r, fresh))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_reduce_stage<O: CompressionOracle>(
    reader: &mut WireReader<'_>,
    channel: &mut OracleChannel<O>,
    anchors_count: usize,
    dim: usize,
    fold_bits: u32,
    fresh_counts: &[usize],
    mut anchors: Vec<Evaluation>,
    target: &mut F128,
    folds: &mut Vec<F128>,
    probes: &mut Vec<(Evaluation, F128)>,
) -> Result<VerifiedExit, &'static str> {
    let depth = fresh_counts.len();
    if depth == 0 {
        return Err("empty stage schedule");
    }
    let fold_bound = 1u64 << (fold_bits + 7);
    let mut challenges = Vec::with_capacity(depth);
    let mut final_fresh = Vec::new();
    let mut i = 0usize;
    while i < depth {
        let z = fresh_counts[i];
        let last = i + 1 == depth;
        let (r, fresh) = verify_reduce_round(
            reader,
            channel,
            anchors_count,
            z,
            dim - 1 - i,
            fold_bits,
            fold_bound,
            last,
            &mut anchors,
            target,
            folds,
            probes,
        )?;
        challenges.push(r);
        if last {
            final_fresh = fresh;
        }
        i += 1;
    }
    append_evaluations(&mut anchors, &final_fresh);
    Ok(VerifiedExit {
        pending: anchors,
        challenges,
    })
}

fn eval_terminal_positions(
    domain: &super::encoder::domain::Domain,
    h: &[F128],
    positions: &[usize],
) -> Vec<F128> {
    let mut out = Vec::with_capacity(positions.len());
    let mut j = 0usize;
    while j < positions.len() {
        out.push(domain.terminal_value(h, positions[j]));
        j += 1;
    }
    out
}

fn init_merkle_nodes(queries: usize) -> Vec<(usize, Digest)> {
    let mut nodes = Vec::with_capacity(queries);
    let mut k = 0usize;
    while k < queries {
        nodes.push((0usize, [0u8; 32]));
        k += 1;
    }
    nodes
}

fn observe_siblings<O: CompressionOracle>(channel: &mut OracleChannel<O>, siblings: &[Digest]) {
    let mut d_idx = 0usize;
    while d_idx < siblings.len() {
        channel.observe_digest(&siblings[d_idx]);
        d_idx += 1;
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_open_stage<O: CompressionOracle>(
    reader: &mut WireReader<'_>,
    channel: &mut OracleChannel<O>,
    stage_id: u16,
    log_n: usize,
    queries: usize,
    query_bits: u32,
    width: usize,
    domain: &super::encoder::domain::Domain,
    root: &Digest,
    folds: &[F128],
    terminal: Option<&[F128]>,
) -> Result<(Vec<usize>, Vec<F128>), &'static str> {
    let positions =
        super::exchange::read_and_verify_positions(reader, channel, query_bits, log_n, queries)?;
    if positions.len() != queries || !check_sorted_positions(log_n, &positions) {
        return Err("invalid outer query positions");
    }
    let values = match terminal {
        Some(h) => eval_terminal_positions(domain, h, &positions),
        None => super::exchange::read_and_observe_fields(reader, channel, queries)?,
    };
    let fronts = super::exchange::read_and_observe_fields(reader, channel, (width - 1) * queries)?;
    let mut scratch = [F128::ZERO; 32];
    let mut nodes = init_merkle_nodes(queries);
    let Some(siblings) = super::opening::authenticate_with_oracle(
        &mut channel.oracle,
        stage_id,
        folds,
        &positions,
        &values,
        &fronts,
        &mut scratch[..width],
        &mut nodes,
        log_n,
        root,
        reader,
    ) else {
        return Err("outer authentication failed");
    };
    observe_siblings(channel, &siblings);
    Ok((positions, values))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_link_handoff<O: CompressionOracle>(
    reader: &mut WireReader<'_>,
    channel: &mut OracleChannel<O>,
    stage_idx: usize,
    stage_id: u16,
    log_n: usize,
    queries: usize,
    query_bits: u32,
    width: usize,
    domain: &super::encoder::domain::Domain,
    next_anchors: usize,
    next_dim: usize,
    entry_root: &Digest,
    exit: VerifiedExit,
    target: &mut F128,
    folds: &[F128],
    probes: &mut Vec<(Evaluation, F128)>,
    links: &mut Vec<LinkRecord>,
) -> Result<VerifiedEntry, &'static str> {
    let next_entry = verify_bind_entry(reader, channel, next_anchors, next_dim)?;
    let (positions, values) = verify_open_stage(
        reader,
        channel,
        stage_id,
        log_n,
        queries,
        query_bits,
        width,
        domain,
        entry_root,
        &exit.challenges,
        None,
    )?;
    let split = exit.pending.len();
    let weights = super::exchange::read_and_draw_bounded(
        reader,
        channel,
        LINK_BITS,
        split + positions.len(),
        4,
        1u64 << 32,
    )?;
    let ood = &weights[..split];
    let leaves = &weights[split..];
    mix_evaluations(target, probes, &exit.pending, ood);
    *target = target.xor(dot(&values, leaves));
    links.push(LinkRecord {
        stage_idx,
        positions,
        weights: crate::inner::copy_f128_slice(leaves),
        depth: folds.len(),
    });
    Ok(next_entry)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_terminal_stage<O: CompressionOracle>(
    reader: &mut WireReader<'_>,
    channel: &mut OracleChannel<O>,
    stage_id: u16,
    log_n: usize,
    queries: usize,
    query_bits: u32,
    width: usize,
    domain: &super::encoder::domain::Domain,
    entry_root: &Digest,
    exit: VerifiedExit,
) -> Result<Vec<F128>, &'static str> {
    let count = exit.pending.len();
    let tail = super::exchange::read_and_observe_fields(reader, channel, TERMINAL - count)?;
    let h = terminal::reconstruct(&exit.pending, &tail)?;
    verify_open_stage(
        reader,
        channel,
        stage_id,
        log_n,
        queries,
        query_bits,
        width,
        domain,
        entry_root,
        &exit.challenges,
        Some(&h),
    )?;
    Ok(h)
}

pub(crate) fn verify_outer_stages<O: CompressionOracle>(
    reader: &mut WireReader<'_>,
    channel: &mut OracleChannel<O>,
    dom0: &super::encoder::domain::Domain,
    dom1: &super::encoder::domain::Domain,
    dom2: &super::encoder::domain::Domain,
    entry0: VerifiedEntry,
    initial_target: F128,
) -> Result<VerifiedOuterStages, &'static str> {
    let mut target = initial_target;
    let mut folds = Vec::with_capacity(13);
    let mut probes = Vec::new();
    let mut links = Vec::with_capacity(2);

    let s0 = super::STAGES[0];
    let s1 = super::STAGES[1];
    let s2 = super::STAGES[2];

    let exit0 = verify_reduce_stage(
        reader,
        channel,
        s0.anchors,
        s0.dim(),
        s0.fold_bits,
        s0.fresh,
        entry0.anchors,
        &mut target,
        &mut folds,
        &mut probes,
    )?;
    let entry1 = verify_link_handoff(
        reader,
        channel,
        0,
        0,
        s0.log_n,
        s0.queries,
        s0.query_bits,
        s0.width(),
        dom0,
        s1.anchors,
        s1.dim(),
        &entry0.root,
        exit0,
        &mut target,
        &folds,
        &mut probes,
        &mut links,
    )?;

    let exit1 = verify_reduce_stage(
        reader,
        channel,
        s1.anchors,
        s1.dim(),
        s1.fold_bits,
        s1.fresh,
        entry1.anchors,
        &mut target,
        &mut folds,
        &mut probes,
    )?;
    let entry2 = verify_link_handoff(
        reader,
        channel,
        1,
        1,
        s1.log_n,
        s1.queries,
        s1.query_bits,
        s1.width(),
        dom1,
        s2.anchors,
        s2.dim(),
        &entry1.root,
        exit1,
        &mut target,
        &folds,
        &mut probes,
        &mut links,
    )?;

    let exit2 = verify_reduce_stage(
        reader,
        channel,
        s2.anchors,
        s2.dim(),
        s2.fold_bits,
        s2.fresh,
        entry2.anchors,
        &mut target,
        &mut folds,
        &mut probes,
    )?;
    let h = verify_terminal_stage(
        reader,
        channel,
        2,
        s2.log_n,
        s2.queries,
        s2.query_bits,
        s2.width(),
        dom2,
        &entry2.root,
        exit2,
    )?;

    Ok(VerifiedOuterStages {
        target,
        folds,
        probes,
        links,
        h,
    })
}

pub(crate) fn inner_error_msg(err: crate::inner::InnerError) -> &'static str {
    match err {
        crate::inner::InnerError::Channel(e) => super::exchange::channel_error_msg(e),
        crate::inner::InnerError::LengthMismatch => "inner proof: length mismatch",
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_key_with_oracle<O: CompressionOracle>(
    s0_anchors: usize,
    s0_dim: usize,
    masks: &super::layout::MaskSchedule,
    enc0_k: usize,

    d0: &super::encoder::domain::Domain,

    enc1_k: usize,

    d1: &super::encoder::domain::Domain,

    d2: &super::encoder::domain::Domain,
    reader: &mut WireReader<'_>,
    channel: &mut OracleChannel<O>,
    circuit: &crate::r1cs::CircuitLayout,
    layout: &crate::composition::CompositionLayout,
    public: &[F128],
    inner_proof: &crate::inner::InnerProof,
    pow: crate::inner::InnerPowConfig,
    responses: &crate::composition::Responses,
) -> Result<(), &'static str> {
    let (packet_log, port_log, _) = circuit.verifier_dimensions();
    let entry0 = verify_bind_entry(reader, channel, s0_anchors, s0_dim)?;
    let chals = match crate::inner::verify_inner_transcript(packet_log, inner_proof, pow, channel) {
        Ok(c) => c,
        Err(e) => return Err(inner_error_msg(e)),
    };
    let crossing = crate::composition::bridge::verify_crossing(
        port_log,
        masks,
        &chals,
        &inner_proof.cts,
        responses,
        reader,
        channel,
    )?;
    let stages = verify_outer_stages(reader, channel, d0, d1, d2, entry0, crossing.target)?;
    let eq = eq_table_boolean(&stages.folds);
    let linear = crate::composition::bridge::eval_linear_terminal(
        circuit,
        layout,
        public,
        &crossing.batch,
        &stages.h,
        &eq,
    );
    let outer_terms = eval_outer_terminal_terms(
        enc0_k,
        d0,
        enc1_k,
        d1,
        masks,
        &crossing.mask_weights,
        crossing.alpha,
        &stages.folds,
        &stages.probes,
        &stages.links,
        &stages.h,
        &eq,
    );
    if linear.xor(outer_terms) != stages.target {
        return Err("outer final linear equation failed");
    }
    Ok(())
}

impl Key<'_> {
    pub(crate) fn execute<'a>(
        &'a self,
        io: &mut Exchange<'_>,
        word: Option<PhaseBuffer<F128>>,
        app: impl FnOnce(&mut ChainedChannel, Option<&[F128]>) -> Result<Application<'a>, String>,
    ) -> Result<(), String> {
        let entry = Entry::bind(io, &self.encoders[0], word)?;
        let application = app(&mut io.channel, entry.word())?;
        let weights = MaskWeights::draw(self.masks, &mut io.channel)
            .map_err(|e| String::from(super::exchange::channel_error_msg(e)))?;
        let mu = io.fields(1, entry.word().map(|w| vec![weights.evaluate(|i| w[i])]))?[0];
        let alpha = io.draw(MASK_BITS, 1)?[0];
        let claim = Running::start(application, weights, mu, alpha)?;
        self.finish_stages(io, entry, claim)
    }

    fn finish_stages<'a>(
        &'a self,
        io: &mut Exchange<'_>,
        mut entry: Entry,
        mut claim: Running<'a>,
    ) -> Result<(), String> {
        for (i, code) in self.encoders.iter().enumerate() {
            let exit = entry.reduce(io, code, &mut claim, self.masks)?;
            if let Some(next) = self.encoders.get(i + 1) {
                let next_entry = Entry::bind(io, next, exit.folded)?;
                let (positions, values) = entry.open(io, code, &exit.challenges, None)?;

                if let Some(audit) = &mut claim.audit {
                    audit.open(code, &positions)?;
                }
                // A fresh simultaneous link draw binds the new root and
                // anchors, every old exit equation, and authenticated values.
                let weights = io.draw(LINK_BITS, exit.pending.len() + positions.len())?;
                let (ood, leaves) = weights.split_at(exit.pending.len());
                claim.mix(exit.pending, ood);
                claim.link(code, positions, &values, leaves);
                entry = next_entry;
            } else {
                let h = terminal::exchange(io, &exit.pending, exit.folded.as_deref())?;
                let (positions, _) = entry.open(io, code, &exit.challenges, Some(&h))?;

                if let Some(audit) = &mut claim.audit {
                    audit.open(code, &positions)?;
                }
                return claim.finish(self, &h);
            }
        }
        unreachable!("fixed nonempty schedule")
    }
}
