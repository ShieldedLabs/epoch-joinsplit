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
    let mut v = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        v.push(F128::ZERO);
        i += 1;
    }
    if !read_fields(reader, &mut v) {
        return Err("unexpected EOF in proof");
    }
    channel.observe_slice(&v);
    Ok(v)
}

pub(crate) fn read_and_observe_field(
    reader: &mut WireReader<'_>,
    channel: &mut impl VerifierChannel,
) -> Result<F128, &'static str> {
    let mut buf = [F128::ZERO; 1];
    if !read_fields(reader, &mut buf) {
        return Err("unexpected EOF in proof");
    }
    channel.observe_slice(&buf);
    Ok(buf[0])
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
    let mut out = Vec::with_capacity(count);
    let mut i = 0usize;
    while i < count {
        let start = i * dim;
        out.push(crate::inner::copy_f128_slice(&flat[start..start + dim]));
        i += 1;
    }
    Ok(out)
}

pub(crate) fn read_and_verify_positions<O: crate::compression::CompressionOracle>(
    reader: &mut WireReader<'_>,
    channel: &mut crate::transcript::OracleChannel<O>,
    query_bits: u32,
    log_n: usize,
    queries: usize,
) -> Result<Vec<usize>, &'static str> {
    let nonce = reader.read_nonce(4)?;
    match channel.verify_positions(nonce, query_bits, 1u64 << 32, log_n, queries) {
        Ok(v) => Ok(v),
        Err(e) => Err(query_error_msg(e)),
    }
}

pub(crate) enum Wire<'a> {
    Write(Vec<u8>),
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "test replay of the prover stage order")
    )]
    Read(WireReader<'a>),
}
pub(crate) struct Exchange<'a> {
    pub channel: ChainedChannel,
    pub wire: Wire<'a>,
}

impl Exchange<'_> {
    pub fn fields(&mut self, n: usize, sent: Option<Vec<F128>>) -> Result<Vec<F128>, String> {
        match &mut self.wire {
            Wire::Write(out) => {
                let v = sent.expect("missing local field message");
                assert_eq!(v.len(), n);
                for &x in &v {
                    push_f128(out, x);
                }
                self.channel.observe_slice(&v);
                Ok(v)
            }
            Wire::Read(r) => read_and_observe_fields(r, &mut self.channel, n).map_err(String::from),
        }
    }

    pub fn digest(&mut self, sent: Option<Digest>) -> Result<Digest, String> {
        let d = match &mut self.wire {
            Wire::Write(out) => {
                let d = sent.expect("missing local digest");
                out.extend_from_slice(&d);
                d
            }
            Wire::Read(r) => r.read_digest()?,
        };
        self.channel.observe_digest(&d);
        Ok(d)
    }

    pub fn points(&mut self, count: usize, dim: usize) -> Vec<Vec<F128>> {
        // A draw without grinding is identical on both sides.
        sample_points(&mut self.channel, count, dim).expect("unfiltered 0-PoW draw cannot fail")
    }

    pub fn draw(&mut self, bits: u32, count: usize) -> Result<Vec<F128>, String> {
        let width = if bits <= 9 { 2 } else { 4 };
        self.draw_bounded(bits, count, width, 1u64 << (8 * width))
    }

    /// Each fresh probe pays for the entire reply/nonce family. Its budget
    /// is 128 times the reciprocal tag pass probability, independent of
    /// how many bits the wire reserves for a nonce.
    pub fn fold_coins(&mut self, stage: Stage, count: usize) -> Result<Vec<F128>, String> {
        let bits = stage.fold_bits;
        self.draw_bounded(bits, count, 4, 1u64 << (bits + 7))
    }

    fn draw_bounded(
        &mut self,
        bits: u32,
        count: usize,
        width: usize,
        bound: u64,
    ) -> Result<Vec<F128>, String> {
        match &mut self.wire {
            Wire::Write(out) => {
                let (nonce, v) = self
                    .channel
                    .sample_filtered_vec_with_pow(bits, bound, count, |_| true)
                    .ok_or("challenge space exhausted")?;
                push_nonce(out, nonce, width)?;
                Ok(v)
            }
            Wire::Read(r) => read_and_draw_bounded(r, &mut self.channel, bits, count, width, bound)
                .map_err(String::from),
        }
    }

    pub fn positions(&mut self, s: Stage) -> Result<Vec<usize>, String> {
        // Each profile permits at most 64 draws per nonce, including duplicates.
        // Three words fit in counter zero and eight more blocks suffice.
        let sample =
            |xof: &mut crate::transcript::XofCursor| xof.read_positions(s.log_n, s.queries);
        let bound = 1u64 << 32;
        match &mut self.wire {
            Wire::Write(out) => {
                let (nonce, v) = self
                    .channel
                    .grind_from_nonce(s.query_bits, 0, bound, sample)
                    .ok_or("query space exhausted")?;
                push_nonce(out, nonce, 4)?;
                Ok(v)
            }
            Wire::Read(r) => self
                .channel
                .verify_from_nonce(r.read_nonce(4)?, s.query_bits, bound, sample)
                .map_err(|e| String::from(query_error_msg(e))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::STAGES;

    #[test]
    fn query_draw_limit_applies_to_both_sides() {
        // With the tag disabled, nonce zero always reaches the sampler.
        // Even a stream with no duplicates cannot return 65 positions.
        let mut stage = STAGES[0];
        stage.query_bits = 0;
        stage.queries = 65;
        let channel = ChainedChannel::new([7; 32]);
        let mut read = Exchange {
            channel,
            wire: Wire::Read(WireReader::new(&[0; 4])),
        };
        assert!(
            read.positions(stage)
                .unwrap_err()
                .contains("ChallengeRejected")
        );
        assert_eq!(read.channel, channel);
        let mut write = Exchange {
            channel,
            wire: Wire::Write(Vec::new()),
        };
        assert_eq!(write.positions(stage).unwrap_err(), "query space exhausted");
        assert_eq!(write.channel, channel);
        assert!(matches!(write.wire, Wire::Write(bytes) if bytes.is_empty()));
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
                let mut io = Exchange {
                    channel: channel(),
                    wire: Wire::Read(WireReader::new(&bytes)),
                };
                assert!(
                    io.fold_coins(stage, 1)
                        .unwrap_err()
                        .contains("NonceOutOfBounds")
                );
            }
            let mut io = Exchange {
                channel: channel(),
                wire: Wire::Write(Vec::new()),
            };
            let sent = io.fold_coins(stage, 1).unwrap();
            let Wire::Write(bytes) = io.wire else {
                unreachable!()
            };
            assert!(u64::from(u32::from_le_bytes(bytes[..].try_into().unwrap())) < limit);
            let mut read = Exchange {
                channel: channel(),
                wire: Wire::Read(WireReader::new(&bytes)),
            };
            assert_eq!(read.fold_coins(stage, 1).unwrap(), sent);
        }
    }
}
