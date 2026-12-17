//! The only order of moves. A stage opens its original word after committing
//! the next word and binding all of the next entry answers.
use super::{
    Key, LINK_BITS, MASK_BITS, Stage, TERMINAL,
    claim::{Application, Deferred, Running},
    encoder::{Commitment, Encoder},
    exchange::{self, Exchange, Wire},
    probes::{self, Anchors, Evaluation, dot},
    terminal,
};
use crate::{
    F128,
    codec::WireReader,
    commitment::merkle::{Digest, check_sorted_positions},
    compression::CompressionOracle,
    eq::eq_table,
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
                let siblings = super::opening::authenticate(
                    reader,
                    &mut crate::compression::Blake3Compression,
                    code.id,
                    s.log_n,
                    folds,
                    &positions,
                    &values,
                    &fronts,
                    &self.root,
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
    root: Digest,
    anchors: Vec<Evaluation>,
}

impl VerifiedEntry {
    fn bind<O: CompressionOracle>(
        reader: &mut WireReader<'_>,
        channel: &mut OracleChannel<O>,
        s: Stage,
    ) -> Result<Self, &'static str> {
        let root = reader.read_digest()?;
        channel.observe_digest(&root);
        let points = exchange::sample_points(channel, s.anchors, s.dim())?;
        let values = exchange::read_and_observe_fields(reader, channel, s.anchors)?;
        Ok(Self {
            root,
            anchors: probes::build_evaluations(points, values),
        })
    }
}

impl Deferred<'_> {
    fn reduce<O: CompressionOracle>(
        &mut self,
        reader: &mut WireReader<'_>,
        channel: &mut OracleChannel<O>,
        s: Stage,
        mut anchors: Vec<Evaluation>,
    ) -> Result<Vec<Evaluation>, &'static str> {
        for (i, &z) in s.fresh.iter().enumerate() {
            let header = exchange::read_and_observe_fields(reader, channel, 2 + s.anchors)?;
            let points = exchange::sample_points(channel, z, s.dim() - 1 - i)?;
            let pairs = exchange::read_and_observe_fields(reader, channel, 2 * z)?;
            let last = i + 1 == s.fresh.len();
            let coins = exchange::read_and_draw_bounded(
                reader,
                channel,
                s.fold_bits,
                if last { 1 } else { 1 + z },
                4,
                1u64 << (s.fold_bits + 7),
            )?;
            let r = coins[0];
            if r == F128::ONE {
                return Err("singular leaf projection");
            }
            probes::project_evaluations(&mut anchors, r, &header[2..]);
            self.target =
                crate::sumcheck::evaluate_linear_round(self.target, header[0], header[1], r);
            self.folds.push(r);
            let fresh = probes::fresh(points, &pairs, r);
            if last {
                anchors.extend(fresh);
                return Ok(anchors);
            }
            self.mix(fresh, &coins[1..]);
        }
        Err("empty stage schedule")
    }
}

fn verify_open_stage<O: CompressionOracle>(
    reader: &mut WireReader<'_>,
    channel: &mut OracleChannel<O>,
    code: &Encoder,
    root: &Digest,
    folds: &[F128],
    terminal: Option<&[F128]>,
) -> Result<(Vec<usize>, Vec<F128>), &'static str> {
    let s = code.shape;
    let positions =
        exchange::read_and_verify_positions(reader, channel, s.query_bits, s.log_n, s.queries)?;
    if positions.len() != s.queries || !check_sorted_positions(s.log_n, &positions) {
        return Err("invalid outer query positions");
    }
    let values = match terminal {
        Some(h) => positions
            .iter()
            .map(|&i| code.terminal_value(h, i))
            .collect(),
        None => exchange::read_and_observe_fields(reader, channel, s.queries)?,
    };
    let fronts = exchange::read_and_observe_fields(reader, channel, (s.width() - 1) * s.queries)?;
    let siblings = super::opening::authenticate(
        reader,
        &mut channel.oracle,
        code.id,
        s.log_n,
        folds,
        &positions,
        &values,
        &fronts,
        root,
    )
    .ok_or("outer authentication failed")?;
    for sibling in siblings {
        channel.observe_digest(sibling);
    }
    Ok((positions, values))
}

impl Key<'_> {
    pub(crate) fn bind_first<O: CompressionOracle>(
        &self,
        reader: &mut WireReader<'_>,
        channel: &mut OracleChannel<O>,
    ) -> Result<VerifiedEntry, &'static str> {
        VerifiedEntry::bind(reader, channel, self.encoders[0].shape)
    }

    pub(crate) fn verify_stages<O: CompressionOracle>(
        &self,
        reader: &mut WireReader<'_>,
        channel: &mut OracleChannel<O>,
        mut entry: VerifiedEntry,
        target: F128,
    ) -> Result<(Deferred<'_>, Vec<F128>), &'static str> {
        let mut claim = Deferred::new(target);
        for (i, code) in self.encoders.iter().enumerate() {
            let depth = claim.folds.len();
            let pending = claim.reduce(reader, channel, code.shape, entry.anchors)?;
            let folds = &claim.folds[depth..];
            if let Some(next) = self.encoders.get(i + 1) {
                // Bind the next root and all entry answers before opening this word.
                let next_entry = VerifiedEntry::bind(reader, channel, next.shape)?;
                let (positions, values) =
                    verify_open_stage(reader, channel, code, &entry.root, folds, None)?;
                let split = pending.len();
                let mut weights = exchange::read_and_draw_bounded(
                    reader,
                    channel,
                    LINK_BITS,
                    split + positions.len(),
                    4,
                    1u64 << 32,
                )?;
                claim.mix(pending, &weights[..split]);
                weights.drain(..split);
                claim.link(code, positions, &values, weights);
                entry = next_entry;
            } else {
                let tail =
                    exchange::read_and_observe_fields(reader, channel, TERMINAL - pending.len())?;
                let h = terminal::reconstruct(&pending, &tail)?;
                verify_open_stage(reader, channel, code, &entry.root, folds, Some(&h))?;
                return Ok((claim, h));
            }
        }
        unreachable!("fixed nonempty schedule")
    }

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
                return claim.finish(&h);
            }
        }
        unreachable!("fixed nonempty schedule")
    }
}
