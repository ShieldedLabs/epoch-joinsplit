//! The only order of moves. A stage opens its original word after committing
//! the next word and binding all of the next entry answers.
use super::{
    Key, LINK_BITS, LinearClaim, MASK_BITS, Stage, TERMINAL,
    claim::{Claim, Round},
    encoder::{Commitment, Encoder},
    exchange::{self, Exchange},
    probes::{self, Anchors, Evaluation, dot},
    terminal,
};
use crate::{
    F128,
    codec::WireReader,
    commitment::merkle::{Digest, check_sorted_positions},
    compression::CompressionOracle,
    eq::eq_table_boolean,
    outer::layout::MaskWeights,
    phase_buffer::PhaseBuffer,
    sumcheck::{fold_layer_into, sum_linear_pairs},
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

    // Preserve the original word for opening. Only the first fold needs
    // a new destination, subsequent folds reuse its prefix.
    fn reduce(
        &mut self,
        io: &mut Exchange,
        s: Stage,
        claim: &mut Claim,
        q: &mut PhaseBuffer<F128>,
    ) -> Result<(PhaseBuffer<F128>, Vec<Evaluation>), String> {
        let anchors = std::mem::take(&mut self.anchors.live);
        // A coordinate of one can annihilate a whole masked prefix.
        if anchors.iter().any(|e| e.point.contains(&F128::ONE)) {
            return Err("degenerate outer anchor".into());
        }
        let mut folded = PhaseBuffer::<F128>::default();
        let pending = claim.reduce(s, anchors, |claim, input| {
            let excluded = claim.materialize(q)?;
            let word = if folded.is_empty() {
                &self.word
            } else {
                &folded
            };
            let [a, b, d] = sum_linear_pairs(word, q, true);
            debug_assert_eq!(b.xor(d), claim.target);
            let mut header = Vec::with_capacity(2 + s.anchors);
            header.extend([a, d]);
            header.extend(self.anchors.slopes(input.anchors));
            io.fields(&header);
            let points = io.points(input.fresh, input.dim);
            if points.iter().any(|p| p.contains(&F128::ONE)) {
                return Err(String::from("degenerate outer evaluation"));
            }
            let pairs = probes::endpoints(word, &points);
            io.fields(&pairs);
            let coins = io.fold_coins(s, input.coins)?;
            let r = coins[0];
            // The inherited RS coordinates are in GF(2^64). Staying
            // outside it excludes 0, 1 and every singular RS projection.
            if r.hi() == 0 || excluded.contains(&r) {
                return Err("singular leaf projection".into());
            }
            self.anchors.fold(r);
            super::fold(q, r);
            if folded.is_empty() {
                folded = PhaseBuffer::zeroed_field(self.word.len() / 2);
                fold_layer_into(&self.word, &mut folded, r, true);
            } else {
                super::fold(&mut folded, r);
            }
            Ok(Round {
                header,
                points,
                pairs,
                coins,
            })
        })?;
        Ok((folded, pending))
    }

    fn open(
        self,
        io: &mut Exchange,
        code: &Encoder,
        folds: Option<&[F128]>,
    ) -> Result<(Vec<usize>, Vec<F128>), String> {
        let s = code.shape;
        let positions = io.positions(s)?;
        let (leaves, path) = self.commitment.open(code, &self.word, &positions);
        // Terminal values are reconstructed by the verifier and never sent.
        let values = if let Some(folds) = folds {
            let eq = eq_table_boolean(folds);
            let values: Vec<_> = leaves
                .chunks_exact(s.width())
                .map(|leaf| dot(leaf, &eq))
                .collect();
            io.fields(&values);
            values
        } else {
            Vec::new()
        };
        for leaf in leaves.chunks_exact(s.width()) {
            io.fields(&leaf[1..]);
        }
        for d in path {
            io.digest(d);
        }
        Ok((positions, values))
    }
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
        Some(h) => positions
            .iter()
            .map(|&i| code.domain.terminal_value(h, i))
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
    ) -> Result<(Claim<'_>, Vec<F128>), &'static str> {
        let mut claim = Claim::new(target);
        for (i, code) in self.encoders.iter().enumerate() {
            let depth = claim.folds.len();
            let s = code.shape;
            let pending = claim.reduce(s, entry.anchors, |_, input| {
                let header = exchange::read_and_observe_fields(reader, channel, 2 + s.anchors)?;
                let points = exchange::sample_points(channel, input.fresh, input.dim)?;
                let pairs = exchange::read_and_observe_fields(reader, channel, 2 * input.fresh)?;
                let coins = exchange::read_fold_coins(reader, channel, s, input.coins)?;
                if coins[0] == F128::ONE {
                    return Err("singular leaf projection");
                }
                Ok(Round {
                    header,
                    points,
                    pairs,
                    coins,
                })
            })?;
            let folds = &claim.folds[depth..];
            if let Some(next) = self.encoders.get(i + 1) {
                // Bind the next root and all entry answers before opening this word.
                let next_entry = VerifiedEntry::bind(reader, channel, next.shape)?;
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
                claim.link(code, pending, positions, &values, weights);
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

    pub(crate) fn execute(
        &self,
        io: &mut Exchange,
        word: PhaseBuffer<F128>,
        app: impl FnOnce(&mut ChainedChannel, &[F128]) -> Result<LinearClaim, String>,
    ) -> Result<(), String> {
        let mut entry = Entry::bind(io, &self.encoders[0], word);
        let LinearClaim { mut q, target } = app(&mut io.channel, &entry.word)?;
        let weights = MaskWeights::draw(self.masks, &mut io.channel)
            .map_err(|e| String::from(super::exchange::channel_error_msg(e)))?;
        let mu = weights.evaluate(|i| entry.word[i]);
        io.fields(&[mu]);
        let alpha = io.draw(MASK_BITS, 1)?[0];
        if alpha == F128::ZERO {
            return Err("zero mask coefficient".into());
        }
        weights.install(&mut q, alpha)?;
        let mut claim = Claim::new(target.xor(mu.mul(alpha)));
        let mut samples: [Vec<usize>; 3] = Default::default();

        for (i, code) in self.encoders.iter().enumerate() {
            let depth = claim.folds.len();
            let (folded, pending) = entry.reduce(io, code.shape, &mut claim, &mut q)?;
            if let Some(next) = self.encoders.get(i + 1) {
                let next_entry = Entry::bind(io, next, folded);
                let (positions, values) = entry.open(io, code, Some(&claim.folds[depth..]))?;

                // A fresh simultaneous link draw binds the new root and
                // anchors, every old exit equation, and authenticated values.
                let weights = io.draw(LINK_BITS, pending.len() + positions.len())?;
                samples[i] = positions.clone();
                claim.link(code, pending, positions, &values, weights);
                entry = next_entry;
            } else {
                terminal::exchange(io, &pending, &folded)?;
                let (positions, _) = entry.open(io, code, None)?;
                samples[i] = positions;
                super::query::check(&self.encoders, &samples)?;
                if dot(&q, &folded) != claim.target {
                    return Err("outer final linear equation failed".into());
                }
                return Ok(());
            }
        }
        unreachable!("fixed nonempty schedule")
    }
}
