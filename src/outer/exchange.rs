//! One transcript and one canonical wire order for both sides. No counts
//! come from the proof, including the number of multiproof siblings.
use super::Stage;
use crate::{
    F128,
    codec::{WireReader, push_f128, push_nonce, read_fields},
    commitment::merkle::Digest,
    transcript::{ChainedChannel, ChannelError, ProverChannel, VerifierChannel},
};

pub(crate) const fn channel_error_msg(e: ChannelError) -> &'static str {
    match e {
        ChannelError::InvalidPowNonce => "bad outer challenge: InvalidPowNonce",
        ChannelError::NonceOutOfBounds => "bad outer challenge: NonceOutOfBounds",
        ChannelError::NonZeroNonceWithoutPow => "bad outer challenge: NonZeroNonceWithoutPow",
        ChannelError::ChallengeRejected => "bad outer challenge: ChallengeRejected",
    }
}

pub(crate) const fn query_error_msg(e: ChannelError) -> &'static str {
    match e {
        ChannelError::InvalidPowNonce => "bad query tag: InvalidPowNonce",
        ChannelError::NonceOutOfBounds => "bad query tag: NonceOutOfBounds",
        ChannelError::NonZeroNonceWithoutPow => "bad query tag: NonZeroNonceWithoutPow",
        ChannelError::ChallengeRejected => "bad query tag: ChallengeRejected",
    }
}

pub(crate) fn read_and_observe_fields(
    reader: &mut WireReader<'_>,
    channel: &mut impl VerifierChannel,
    n: usize,
) -> Result<Vec<F128>, &'static str> {
    let v = take_fields(reader, n)?;
    channel.observe_slice(&v);
    Ok(v)
}

pub(super) fn take_fields(
    reader: &mut WireReader<'_>,
    n: usize,
) -> Result<Vec<F128>, &'static str> {
    let mut v = vec![F128::ZERO; n];
    if !read_fields(reader, &mut v) {
        return Err("unexpected EOF in proof");
    }
    Ok(v)
}

pub(crate) fn read_and_draw_bounded(
    reader: &mut WireReader<'_>,
    channel: &mut impl VerifierChannel,
    bits: u32,
    count: usize,
    width: usize,
    bound: u64,
) -> Result<Vec<F128>, &'static str> {
    let nonce = reader.read_nonce(width)?;
    match channel.verify_and_sample_filtered_vec(nonce, bits, bound, count, |_| true) {
        Ok(v) => Ok(v),
        Err(e) => Err(channel_error_msg(e)),
    }
}

pub(crate) fn sample_points(
    channel: &mut impl VerifierChannel,
    count: usize,
    dim: usize,
) -> Result<Vec<Vec<F128>>, &'static str> {
    let flat = match channel.verify_and_sample_vec(0, 0, count * dim) {
        Ok(v) => v,
        Err(e) => return Err(channel_error_msg(e)),
    };
    let mut points = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        let start = i * dim;
        points.push(flat[start..start + dim].to_vec());
        i += 1;
    }
    Ok(points)
}

pub(crate) fn read_and_verify_positions<O: crate::compression::CompressionOracle>(
    reader: &mut WireReader<'_>,
    channel: &mut crate::transcript::OracleChannel<O>,
    s: Stage,
) -> Result<Vec<usize>, &'static str> {
    let nonce = reader.read_nonce(4)?;
    match channel.verify_positions(nonce, s.query_bits, 1u64 << 32, s.log_n, s.queries) {
        Ok(v) => Ok(v),
        Err(e) => Err(query_error_msg(e)),
    }
}

/// Each fresh probe pays for the entire reply/nonce family. Its budget
/// is 128 times the reciprocal tag pass probability, independent of wire width.
fn fold_bound(bits: u32) -> u64 {
    1u64 << (bits + 7)
}

pub(super) fn read_fold_coins(
    reader: &mut WireReader<'_>,
    channel: &mut impl VerifierChannel,
    bits: u32,
    count: usize,
) -> Result<Vec<F128>, &'static str> {
    read_and_draw_bounded(reader, channel, bits, count, 4, fold_bound(bits))
}

pub(crate) struct Exchange {
    pub channel: ChainedChannel,
    pub wire: Vec<u8>,
    #[cfg(test)]
    pub(crate) audit: Option<super::privacy_audit::Trace>,
}

impl Exchange {
    pub fn fields(&mut self, values: &[F128]) {
        #[cfg(test)]
        if let Some(trace) = &mut self.audit {
            trace.fields.extend_from_slice(values);
            return;
        }
        for &x in values {
            push_f128(&mut self.wire, x);
        }
        self.channel.observe_slice(values);
    }

    pub fn digest(&mut self, d: Digest) {
        #[cfg(test)]
        if self.audit.is_some() {
            return;
        }
        self.wire.extend_from_slice(&d);
        self.channel.observe_digest(&d);
    }

    pub fn points(&mut self, count: usize, dim: usize) -> Vec<Vec<F128>> {
        // A draw without grinding is identical on both sides.
        sample_points(&mut self.channel, count, dim).expect("unfiltered 0-PoW draw cannot fail")
    }

    pub fn draw(&mut self, bits: u32, count: usize) -> Result<Vec<F128>, String> {
        let width = if bits <= 9 { 2 } else { 4 };
        self.draw_bounded(bits, count, width, 1u64 << (8 * width))
    }

    pub fn fold_coins(&mut self, stage: Stage, count: usize) -> Result<Vec<F128>, String> {
        self.draw_bounded(stage.fold_bits, count, 4, fold_bound(stage.fold_bits))
    }

    fn draw_bounded(
        &mut self,
        bits: u32,
        count: usize,
        width: usize,
        bound: u64,
    ) -> Result<Vec<F128>, String> {
        #[cfg(test)]
        if self.audit.is_some() {
            return Ok(self.channel.verify_and_sample_vec(0, 0, count).unwrap());
        }
        let (nonce, v) = self
            .channel
            .sample_filtered_vec_with_pow(bits, bound, count, |_| true)
            .ok_or("challenge space exhausted")?;
        push_nonce(&mut self.wire, nonce, width)?;
        Ok(v)
    }

    pub fn positions(&mut self, s: Stage, linked: bool) -> Result<Vec<usize>, String> {
        #[cfg(test)]
        if let Some(trace) = &self.audit {
            return Ok(trace.positions(s));
        }
        // Each profile permits at most 64 draws per nonce, including duplicates.
        // Three words fit in counter zero and eight more blocks suffice.
        // A linked pair differing only in bit zero has the same suffix.
        // Skip that nonce before committing the sample. The last stage
        // has no successor and takes any distinct positions.
        let sample = |xof: &mut crate::transcript::XofCursor| {
            let xs = xof.read_positions(s.log_n, s.queries)?;
            (!linked || xs.windows(2).all(|p| p[0] / 2 != p[1] / 2)).then_some(xs)
        };
        let bound = 1u64 << 32;
        let (nonce, v) = self
            .channel
            .grind_from_nonce(s.query_bits, 0, bound, sample)
            .ok_or("query space exhausted")?;
        push_nonce(&mut self.wire, nonce, 4)?;
        Ok(v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::STAGES;

    #[test]
    fn skip_paired_nonce_only_when_linking() {
        // Make a pair common. Both choices must replay in the same verifier.
        let s = Stage {
            log_n: 5,
            queries: 9,
            query_bits: 2,
            ..STAGES[0]
        };
        let sample = |seed, linked| {
            let mut io = Exchange {
                channel: ChainedChannel::new(seed),
                wire: vec![],
                audit: None,
            };
            let xs = io.positions(s, linked).unwrap();
            let mut read =
                crate::transcript::OracleChannel::new(seed, crate::compression::Blake3Compression);
            assert_eq!(
                read_and_verify_positions(&mut WireReader::new(&io.wire), &mut read, s).unwrap(),
                xs
            );
            assert_eq!(read.channel, io.channel);
            xs
        };
        let paired = |xs: &[usize]| xs.windows(2).any(|p| p[0] / 2 == p[1] / 2);
        let seed = (0..32)
            .map(|i| [i; 32])
            .find(|&k| paired(&sample(k, false)))
            .unwrap();
        assert!(!paired(&sample(seed, true)));
    }

    #[test]
    fn query_draw_limit_applies_to_both_sides() {
        // With the tag disabled, nonce zero always reaches the sampler.
        // Even a stream with no duplicates cannot return 65 positions.
        let mut stage = STAGES[0];
        stage.query_bits = 0;
        stage.queries = 65;
        let channel = ChainedChannel::new([7; 32]);
        let mut read =
            crate::transcript::OracleChannel::new([7; 32], crate::compression::Blake3Compression);
        assert!(
            read_and_verify_positions(&mut WireReader::new(&[0; 4]), &mut read, stage)
                .unwrap_err()
                .contains("ChallengeRejected")
        );
        assert_eq!(read.channel, channel);
        let mut write = Exchange {
            channel,
            wire: Vec::new(),
            audit: None,
        };
        assert_eq!(
            write.positions(stage, true).unwrap_err(),
            "query space exhausted"
        );
        assert_eq!(write.channel, channel);
        assert!(write.wire.is_empty());
    }

    #[test]
    fn fold_nonce_budget_is_independent_of_wire_width() {
        for stage in STAGES {
            let limit = 128u64 << stage.fold_bits;
            let channel = || ChainedChannel::new([7; 32]);
            // Find a valid tag outside the budget. It must fail even though
            // the very same nonce passes the full-width transcript check.
            let nonce = (limit..1u64 << 32)
                .find(|&i| {
                    channel()
                        .verify_and_sample_filtered_vec(i, stage.fold_bits, 1 << 32, 1, |_| true)
                        .is_ok()
                })
                .unwrap();
            for i in [limit, nonce, u32::MAX as u64] {
                let bytes = (i as u32).to_le_bytes();
                assert!(
                    read_fold_coins(
                        &mut WireReader::new(&bytes),
                        &mut channel(),
                        stage.fold_bits,
                        1
                    )
                    .unwrap_err()
                    .contains("NonceOutOfBounds")
                );
            }
            let mut io = Exchange {
                channel: channel(),
                wire: Vec::new(),
                audit: None,
            };
            let sent = io.fold_coins(stage, 1).unwrap();
            assert!(u64::from(u32::from_le_bytes(io.wire[..].try_into().unwrap())) < limit);
            assert_eq!(
                read_fold_coins(
                    &mut WireReader::new(&io.wire),
                    &mut channel(),
                    stage.fold_bits,
                    1
                )
                .unwrap(),
                sent
            );
        }
    }
}
