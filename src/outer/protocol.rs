//! The only order of moves. A stage opens its original word after committing
//! the next word and binding all of the next entry answers.
use super::{
    Key, LINK_BITS, LinearClaim, MASK_BITS, Stage, TERMINAL,
    claim::{Deferred, Running},
    encoder::{Commitment, Encoder},
    exchange::{self, Exchange},
    probes::{self, Anchors, Evaluation, dot},
    terminal,
};
use crate::transcript::VerifierChannel;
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
    word: PhaseBuffer<F128>,
    commitment: Commitment,
    anchors: Anchors,
}

impl Entry {
    fn bind(io: &mut Exchange, code: &Encoder, word: PhaseBuffer<F128>) -> Self {
        let commitment = code.commit(&word);
        io.digest(commitment.root());
        let anchors = Anchors::enter(io, code.shape, &word);
        Self {
            word,
            commitment,
            anchors,
        }
    }

    // The original table remains available for sparse Merkle opening.
    fn reduce(
        &mut self,
        io: &mut Exchange,
        code: &Encoder,
        claim: &mut Running,
    ) -> Result<Exit, String> {
        let s = code.shape;
        // A coordinate of one can annihilate a whole masked prefix.
        if self
            .anchors
            .live
            .iter()
            .any(|e| e.point.contains(&F128::ONE))
        {
            return Err("degenerate outer anchor".into());
        }
        let mut folded = PhaseBuffer::default();
        let mut challenges = Vec::with_capacity(s.fresh.len());
        for (i, &z) in s.fresh.iter().enumerate() {
            let word = if i == 0 { &self.word } else { &folded };
            let poly = claim.polynomial(word);
            io.fields(&poly);
            let slopes = self.anchors.slopes();
            io.fields(&slopes);
            let points = io.points(z, s.dim() - 1 - i);
            if points.iter().any(|p| p.contains(&F128::ONE)) {
                return Err("degenerate outer evaluation".into());
            }
            let pairs = probes::endpoints(word, &points);
            io.fields(&pairs);
            let last = i + 1 == s.fresh.len();
            let coins = io.fold_coins(s, if last { 1 } else { 1 + z })?;
            let r = coins[0];
            if r == F128::ZERO || r == F128::ONE || !claim.projects(r) {
                return Err("singular leaf projection".into());
            }

            #[cfg(test)]
            if let Some(trace) = &mut io.audit {
                trace.fold(code, claim.coefficients(), &self.anchors.live, &points, r);
            }
            challenges.push(r);
            self.anchors.project(r, &slopes);
            claim.fold(poly, r);
            if i == 0 {
                folded = PhaseBuffer::zeroed_field(self.word.len() / 2);
                fold_layer_into(&self.word, &mut folded, r, true);
            } else {
                super::fold(&mut folded, r);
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
        io: &mut Exchange,
        code: &Encoder,
        folds: Option<&[F128]>,
    ) -> Result<(Vec<usize>, Vec<F128>), String> {
        let s = code.shape;
        let positions = io.positions(s, folds.is_some())?;
        let (leaves, path) = self.commitment.open(code, &self.word, &positions);
        #[cfg(test)]
        if let Some(trace) = &mut io.audit {
            trace.open(code, &leaves);
        }
        // Terminal values are reconstructed by the verifier and never sent.
        let mut values = Vec::new();
        if let Some(folds) = folds {
            let eq = eq_table(folds);
            values = leaves
                .chunks_exact(s.width())
                .map(|leaf| dot(leaf, &eq))
                .collect();
            io.fields(&values);
        }
        for leaf in leaves.chunks_exact(s.width()) {
            io.fields(&leaf[1..]);
        }
        for d in path {
            io.digest(d);
        }
        Ok((positions, values))
    }
}

struct Exit {
    folded: PhaseBuffer<F128>,
    pending: Vec<Evaluation>,
    challenges: Vec<F128>,
}

pub(crate) struct VerifiedEntry {
    root: Digest,
    anchors: Vec<Evaluation>,
}

impl VerifiedEntry {
    fn bind<O: CompressionOracle>(
        root: Digest,
        values: Vec<F128>,
        channel: &mut OracleChannel<O>,
        s: Stage,
    ) -> Result<Self, &'static str> {
        debug_assert_eq!(values.len(), s.anchors);
        channel.observe_digest(&root);
        let points = exchange::sample_points(channel, s.anchors, s.dim())?;
        channel.observe_slice(&values);
        Ok(Self {
            root,
            anchors: probes::build_evaluations(points, values),
        })
    }
}

/// The public parameters for one fold. Only the last round retains fresh
/// answers for the stage transition or terminal reconstruction.
struct FoldRound {
    anchors: usize,
    bits: u32,
    probes: usize,
    dim: usize,
    last: bool,
}

impl Deferred {
    fn reduce<O: CompressionOracle>(
        &mut self,
        reader: &mut WireReader<'_>,
        channel: &mut OracleChannel<O>,
        s: Stage,
        anchors: &mut Vec<Evaluation>,
    ) -> Result<(), &'static str> {
        if s.fresh.is_empty() {
            return Err("empty stage schedule");
        }
        let dim = s.dim();
        let mut i = 0;
        while i < s.fresh.len() {
            let round = FoldRound {
                anchors: s.anchors,
                bits: s.fold_bits,
                probes: s.fresh[i],
                dim: dim - 1 - i,
                last: i + 1 == s.fresh.len(),
            };
            self.fold_round(reader, channel, round, anchors)?;
            i += 1;
        }
        Ok(())
    }

    fn fold_round<O: CompressionOracle>(
        &mut self,
        reader: &mut WireReader<'_>,
        channel: &mut OracleChannel<O>,
        s: FoldRound,
        anchors: &mut Vec<Evaluation>,
    ) -> Result<(), &'static str> {
        let z = s.probes;
        let header = exchange::read_and_observe_fields(reader, channel, 2 + s.anchors)?;
        let points = exchange::sample_points(channel, z, s.dim)?;
        let pairs = exchange::read_and_observe_fields(reader, channel, 2 * z)?;
        let coins =
            exchange::read_fold_coins(reader, channel, s.bits, if s.last { 1 } else { 1 + z })?;
        let r = coins[0];
        if r == F128::ONE {
            return Err("singular leaf projection");
        }
        probes::project_evaluations(anchors, r, &header[2..]);
        self.target = crate::sumcheck::evaluate_linear_round(self.target, header[0], header[1], r);
        self.folds.push(r);
        let mut fresh = probes::fresh(points, &pairs, r);
        if s.last {
            anchors.append(&mut fresh);
        } else {
            self.mix(fresh, &coins[1..]);
        }
        Ok(())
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
    let positions = exchange::read_and_verify_positions(reader, channel, s)?;
    if positions.len() != s.queries || !check_sorted_positions(s.log_n, &positions) {
        return Err("invalid outer query positions");
    }
    let values = match terminal {
        Some(h) => code.domain.terminal_values(h, &positions),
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
    channel.observe_digests(siblings);
    Ok((positions, values))
}

impl Deferred {
    /// Bind the next root and all entry answers before opening this word.
    fn transition<O: CompressionOracle>(
        &mut self,
        reader: &mut WireReader<'_>,
        channel: &mut OracleChannel<O>,
        code: &Encoder,
        next: &Encoder,
        entry: VerifiedEntry,
    ) -> Result<VerifiedEntry, &'static str> {
        let depth = self.folds.len();
        let mut pending = entry.anchors;
        self.reduce(reader, channel, code.shape, &mut pending)?;
        let root = reader.read_digest()?;
        let answers = exchange::take_fields(reader, next.shape.anchors)?;
        let next_entry = VerifiedEntry::bind(root, answers, channel, next.shape)?;
        let folds = &self.folds[depth..];
        let (positions, values) =
            verify_open_stage(reader, channel, code, &entry.root, folds, None)?;
        let weights = exchange::read_and_draw_bounded(
            reader,
            channel,
            LINK_BITS,
            pending.len() + positions.len(),
            4,
            1u64 << 32,
        )?;
        self.combine(pending, positions, &values, weights);
        Ok(next_entry)
    }

    fn disclose<O: CompressionOracle>(
        &mut self,
        reader: &mut WireReader<'_>,
        channel: &mut OracleChannel<O>,
        code: &Encoder,
        entry: VerifiedEntry,
    ) -> Result<Vec<F128>, &'static str> {
        let depth = self.folds.len();
        let mut pending = entry.anchors;
        self.reduce(reader, channel, code.shape, &mut pending)?;
        let tail = exchange::read_and_observe_fields(reader, channel, TERMINAL - pending.len())?;
        let h = terminal::reconstruct(&pending, &tail)?;
        let folds = &self.folds[depth..];
        verify_open_stage(reader, channel, code, &entry.root, folds, Some(&h))?;
        Ok(h)
    }
}

impl Key<'_> {
    pub(crate) fn bind_first<O: CompressionOracle>(
        &self,
        root: Digest,
        answers: [F128; 2],
        channel: &mut OracleChannel<O>,
    ) -> Result<VerifiedEntry, &'static str> {
        VerifiedEntry::bind(root, answers.to_vec(), channel, self.encoders[0].shape)
    }

    pub(crate) fn verify_stages<O: CompressionOracle>(
        &self,
        reader: &mut WireReader<'_>,
        channel: &mut OracleChannel<O>,
        entry: VerifiedEntry,
        target: F128,
    ) -> Result<(Deferred, Vec<F128>), &'static str> {
        let mut claim = Deferred::new(target);
        let [first, second, third] = &self.encoders;
        let entry = claim.transition(reader, channel, first, second, entry)?;
        let entry = claim.transition(reader, channel, second, third, entry)?;
        let h = claim.disclose(reader, channel, third, entry)?;
        Ok((claim, h))
    }

    pub(crate) fn execute(
        &self,
        io: &mut Exchange,
        word: PhaseBuffer<F128>,
        app: impl FnOnce(&mut ChainedChannel, &[F128]) -> Result<LinearClaim, String>,
    ) -> Result<(), String> {
        let mut entry = Entry::bind(io, &self.encoders[0], word);
        let application = app(&mut io.channel, &entry.word)?;
        let weights = MaskWeights::draw(self.masks, &mut io.channel)
            .map_err(|e| String::from(super::exchange::channel_error_msg(e)))?;
        let mu = weights.evaluate(|i| entry.word[i]);
        io.fields(&[mu]);
        let alpha = io.draw(MASK_BITS, 1)?[0];
        let mut claim = Running::start(application, weights, mu, alpha)?;
        let mut samples: [Vec<usize>; 3] = Default::default();

        for (i, code) in self.encoders.iter().enumerate() {
            let exit = entry.reduce(io, code, &mut claim)?;
            if i > 0
                && !super::query::projects(
                    &self.encoders[i - 1].domain,
                    &samples[i - 1],
                    &exit.challenges,
                )
            {
                return Err("singular inherited projection".into());
            }
            if let Some(next) = self.encoders.get(i + 1) {
                let next_entry = Entry::bind(io, next, exit.folded);
                let (positions, values) = entry.open(io, code, Some(&exit.challenges))?;

                // A fresh simultaneous link draw binds the new root and
                // anchors, every old exit equation, and authenticated values.
                let weights = io.draw(LINK_BITS, exit.pending.len() + positions.len())?;
                let (ood, leaves) = weights.split_at(exit.pending.len());
                claim.mix(exit.pending, ood);
                claim.link(code, &positions, &values, leaves);
                samples[i] = positions;
                entry = next_entry;
            } else {
                terminal::exchange(io, &exit.pending, &exit.folded)?;
                #[cfg(test)]
                if let Some(trace) = &mut io.audit {
                    trace.terminal(&exit.folded);
                }
                let (positions, _) = entry.open(io, code, None)?;
                samples[i] = positions;
                super::query::check(&self.encoders, &samples)?;
                return claim.finish(&exit.folded);
            }
        }
        unreachable!("fixed nonempty schedule")
    }
}
