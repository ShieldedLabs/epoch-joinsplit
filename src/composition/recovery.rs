//! Proof generation, transcript replay and verification for Recovery JoinSplit.
use super::{CompositionLayout, ProofTimings, Responses, bridge, wire};
use crate::{
    F128,
    codec::WireReader,
    inner::{InnerPads, InnerPowConfig, InnerProof, prove_inner},
    outer::{self, Exchange},
    phase_buffer::PhaseBuffer,
    r1cs::{CircuitLayout, KernelCircuit, WitnessView, pack_witness_f128, witness::write_private},
    transcript::ChainedChannel,
};
use std::time::Instant;

pub const MAGIC: &[u8; 4] = b"RSM3";

/// Fixed Recovery wire plus the maximum number of distinct Merkle siblings.
pub const MAX_PROOF_BYTES: usize = 83_564;

const INNER: InnerPowConfig = InnerPowConfig {
    init_pow_bits: 5,
    ..InnerPowConfig::TARGET_128
};

pub(crate) const fn inner_pow_bytes() -> [u8; 5] {
    [
        INNER.init_pow_bits as u8,
        INNER.skip_pow_bits as u8,
        INNER.sumcheck_pow_bits as u8,
        INNER.rlc_pow_bits as u8,
        INNER.frob_pow_bits as u8,
    ]
}

/// Recovery transcript seed for the pinned circuit and fixed parameters.
pub fn domain_from_setup(kernel_digest: &[u8; 32], setup: &[u8]) -> Option<[u8; 32]> {
    setup.is_empty().then(|| fixed_domain(kernel_digest))
}

fn fixed_domain(kernel_digest: &[u8; 32]) -> [u8; 32] {
    domain_from_digests(kernel_digest, &outer::setup_digest())
}

pub(crate) fn domain_from_digests(kernel_digest: &[u8; 32], key_digest: &[u8; 32]) -> [u8; 32] {
    let params = inner_pow_bytes();
    let magic: &[u8] = MAGIC;
    ChainedChannel::seed_from_four_parts(magic, kernel_digest, key_digest, &params)
}

fn read_prefix(
    reader: &mut WireReader<'_>,
    packet_log: usize,
) -> Result<(InnerProof, Responses), &'static str> {
    let magic: &[u8] = MAGIC;
    if reader.take(4)? != magic {
        return Err("expected RSM3 proof");
    }
    wire::read_inner(reader, packet_log, INNER)
}

// The pinned inner prefix, first digest and its entry answers, mask evaluation
// and mask nonce must all fit before the verifier can start the channel.

const TAIL_START: usize = 1922 + 32 + 2 * 16 + 16 + 2;

struct Frame {
    inner: InnerProof,
    responses: Responses,
    root: [u8; 32],
    answers: [F128; 2],
    mask: bridge::MaskOpening,
}

// Parsing has no oracle effects. Replay absorbs each value only at its
// transcript position, after drawing all challenges that precede it.
fn parse_frame(bytes: &[u8], packet_log: usize) -> Result<(WireReader<'_>, Frame), &'static str> {
    if bytes.len() < TAIL_START
        || bytes.len() > MAX_PROOF_BYTES
        || bytes.len() % 32 != MAX_PROOF_BYTES % 32
    {
        return Err("invalid RSM3 length");
    }
    let mut reader = WireReader::new(bytes);
    let (inner, responses) = read_prefix(&mut reader, packet_log)?;
    let root = reader.read_digest()?;
    let answers = [reader.read_f128()?, reader.read_f128()?];
    let mask = bridge::MaskOpening {
        value: reader.read_f128()?,
        nonce: reader.read_u16()?,
    };
    Ok((
        reader,
        Frame {
            inner,
            responses,
            root,
            answers,
            mask,
        },
    ))
}

fn begin_with_oracle<'a, O: crate::compression::CompressionOracle>(
    seed: [u8; 32],
    expected: usize,
    public: &[u64],
    bytes: &'a [u8],
    packet_log: usize,
    oracle: O,
) -> Result<(WireReader<'a>, crate::transcript::OracleChannel<O>, Frame), &'static str> {
    let (reader, frame) = parse_frame(bytes, packet_log)?;
    let Some(channel) =
        crate::transcript::OracleChannel::from_public(seed, expected, public, oracle)
    else {
        return Err("invalid public statement");
    };
    Ok((reader, channel, frame))
}

/// Recovery has no public setup bytes.
pub fn generate_setup() -> Result<Vec<u8>, String> {
    Ok(Vec::new())
}

/// Pinned IWK1 circuit with the Recovery witness placement.
pub type RecoveryCircuit = Compiled<CircuitLayout>;

pub struct Compiled<C> {
    circuit: C,
    layout: CompositionLayout,
    masks: outer::MaskSchedule,
    digest: [u8; 32],
    domain: [u8; 32],
}
impl RecoveryCircuit {
    pub fn compile(kernel: KernelCircuit) -> Result<Self, String> {
        Self::compile_pinned(
            kernel,
            include_str!("../../fixtures/recovery/kernel.blake3").trim(),
        )
    }

    fn compile_pinned(kernel: KernelCircuit, expected: &str) -> Result<Self, String> {
        let masks = outer::MaskSchedule::build();
        let digest = *kernel.digest();
        if blake3::Hash::from_bytes(digest).to_hex().as_str() != expected {
            return Err("Recovery requires the pinned Recovery kernel".into());
        }
        let mut circuit = kernel.into_layout();
        if circuit.ports.columns().is_none() {
            return Err("missing packed copies".into());
        }
        let layout = CompositionLayout::compile(&mut circuit, &masks)?;
        // Recovery has no variable setup. Bind the seed to the pinned
        // digest once, alongside the compiled circuit and placement.
        let domain = fixed_domain(&digest);
        Ok(Self {
            circuit,
            layout,
            masks,
            digest,
            domain,
        })
    }

    pub fn kernel_digest(&self) -> &[u8; 32] {
        &self.digest
    }
}

/// The verifier and prover share one circuit, one placement and one mask schedule.
pub type RecoveryKey<'c> = Key<'c, CircuitLayout>;

pub struct Key<'c, C> {
    circuit: &'c C,
    layout: &'c CompositionLayout,
    outer: outer::Key<'c>,
    domain: [u8; 32],
}
impl<'c, C> Key<'c, C> {
    pub(crate) fn new_checked(kernel: &'c Compiled<C>, setup: &[u8]) -> Option<Self> {
        if !setup.is_empty() {
            return None;
        }
        Some(Self {
            circuit: &kernel.circuit,
            layout: &kernel.layout,
            outer: outer::Key::new(&kernel.masks),
            domain: kernel.domain,
        })
    }
}

impl<'c> RecoveryKey<'c> {
    pub fn new(kernel: &'c RecoveryCircuit, setup: &'c [u8]) -> Result<Self, String> {
        Self::new_checked(kernel, setup).ok_or_else(|| String::from("wrong outer setup length"))
    }
    pub fn domain_seed(&self) -> [u8; 32] {
        self.domain
    }
    fn channel(&self, public: &[u64]) -> Result<ChainedChannel, String> {
        ChainedChannel::from_public(
            self.domain,
            self.circuit.public_words,
            public,
            &mut crate::compression::Blake3Compression,
        )
        .ok_or_else(|| "invalid public statement".into())
    }
    pub fn prover(&self, workers: usize) -> Result<RecoveryProver<'_, 'c>, String> {
        if workers == 0 {
            return Err("worker count must be positive".into());
        }
        Ok(RecoveryProver {
            key: self,
            pool: super::build_qos_pool(workers),
        })
    }
}

impl<C> Key<'_, C> {
    /// The returned oracle includes every call made through the last opening.
    /// The concrete BLAKE3 oracle is stateless and is discarded by verify_checked.
    pub(crate) fn verify_with_oracle<O: crate::compression::CompressionOracle>(
        &self,
        public: &[u64],
        bytes: &[u8],
        oracle: O,
    ) -> Result<O, &'static str>
    where
        C: bridge::CircuitEvaluation,
    {
        let (packet_log, port_log, public_words) = self.circuit.verifier_dimensions();
        let (mut reader, mut channel, frame) =
            begin_with_oracle(self.domain, public_words, public, bytes, packet_log, oracle)?;
        let entry = self
            .outer
            .bind_first(frame.root, frame.answers, &mut channel)?;
        let inner = frame.inner;
        let chals = crate::inner::verify_inner_transcript(packet_log, &inner, INNER, &mut channel)
            .map_err(|err| match err {
                crate::inner::InnerError::Channel(e) => outer::exchange::channel_error_msg(e),
                crate::inner::InnerError::LengthMismatch => "inner proof: length mismatch",
            })?;
        let crossing = bridge::verify_crossing(
            port_log,
            self.outer.masks,
            &chals,
            &inner.cts,
            &frame.responses,
            frame.mask,
            &mut channel,
        )?;
        let (claim, h) =
            self.outer
                .verify_stages(&mut reader, &mut channel, entry, crossing.target)?;
        let eq = crate::eq::eq_table_boolean(&claim.folds);
        let linear = bridge::eval_linear_terminal(
            self.circuit,
            self.layout,
            &pack_witness_f128(public),
            &crossing.batch,
            &h,
            &eq,
        );
        let outer = claim.terminal(
            &self.outer.encoders,
            &crossing.mask_weights,
            crossing.alpha,
            &h,
            &eq,
        );
        if linear.xor(outer) != claim.target {
            return Err("outer final linear equation failed");
        }
        reader.finish()?;
        Ok(channel.oracle)
    }
}

impl RecoveryKey<'_> {
    pub(crate) fn verify_checked(&self, public: &[u64], bytes: &[u8]) -> Result<(), &'static str> {
        self.verify_with_oracle(public, bytes, crate::compression::Blake3Compression)
            .map(|_| ())
    }

    pub fn verify(&self, public: &[u64], bytes: &[u8]) -> Result<(), String> {
        self.verify_checked(public, bytes).map_err(String::from)
    }
}

pub struct RecoveryProver<'k, 'c> {
    key: &'k RecoveryKey<'c>,
    pool: rayon::ThreadPool,
}
impl RecoveryProver<'_, '_> {
    pub fn prove(&self, public: &[u64], private: &[u8]) -> Result<Vec<u8>, String> {
        self.prove_with_timings(public, private).map(|p| p.0)
    }
    pub fn prove_with_timings(
        &self,
        public: &[u64],
        private: &[u8],
    ) -> Result<(Vec<u8>, ProofTimings), String> {
        self.pool
            .install(|| self.key.prove_with_timings(public, private))
    }
}

impl RecoveryKey<'_> {
    /// Prove in the current Rayon pool. Install the entire session in one
    /// pool to give loading, setup, proving and verification the same budget.
    pub fn prove_with_timings(
        &self,
        public: &[u64],
        private: &[u8],
    ) -> Result<(Vec<u8>, ProofTimings), String> {
        let mut seed = [0u8; 32];
        getrandom::fill(&mut seed).map_err(|e| e.to_string())?;
        self.run(public, private, &seed)
    }

    fn run(
        &self,
        public: &[u64],
        private: &[u8],
        seed: &[u8; 32],
    ) -> Result<(Vec<u8>, ProofTimings), String> {
        let start = Instant::now();
        let log = self.circuit.packet_log as usize;
        let mut io = Exchange {
            channel: self.channel(public)?,
            wire: Vec::with_capacity(MAX_PROOF_BYTES),
            #[cfg(test)]
            audit: None,
        };

        let mut word = PhaseBuffer::zeroed_field(outer::WORD_LEN);
        self.outer.masks.fill_masks_from_seed(&mut word, seed);
        write_private(self.circuit, public, private, F128::words_mut(&mut word))?;
        let packed = pack_witness_f128(public);
        let pads = InnerPads::from_seed(log, seed);
        self.layout.write_inner_pads(&pads, &mut word);
        let helpers = bridge::Helpers::commit(seed, self.layout, &pads, &mut word);
        let witness_ms = start.elapsed().as_secs_f64() * 1000.;
        let mut inner_bridge_ms = 0.;
        let mut proof = Vec::with_capacity(MAX_PROOF_BYTES);
        proof.extend_from_slice(MAGIC);
        self.outer.execute(&mut io, word, |channel, word| {
            let witness = WitnessView::committed(word, &packed);
            let t = Instant::now();
            let inner = prove_inner(self.circuit, witness, &pads, INNER, channel);
            let (claim, responses) = bridge::prove(
                self.circuit,
                self.layout,
                &packed,
                &inner.proof.wire(&inner.chals),
                inner.q_full,
                &pads,
                helpers,
                channel,
            )?;
            wire::write_inner(&mut proof, log, INNER, &inner.proof, &responses)?;
            inner_bridge_ms = t.elapsed().as_secs_f64() * 1000.;
            Ok(claim)
        })?;
        proof.extend_from_slice(&io.wire);
        let total_ms = start.elapsed().as_secs_f64() * 1000.;
        Ok((
            proof,
            ProofTimings {
                witness_ms,
                inner_bridge_ms,
                total_ms,
                outer_ms: total_ms - witness_ms - inner_bridge_ms,
            },
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::recovery::parse_public_words;

    const VECTOR: &str = include_str!("../../fixtures/recovery/proof.txt");

    impl RecoveryCircuit {
        // A real bridge claim for the fixed-tape outer audit. The independent
        // inner challenge seed keeps this experiment separate from Fiat–Shamir.
        pub(crate) fn audit_claim(seed: &[u8; 32]) -> Result<PhaseBuffer<F128>, String> {
            let kernel = KernelCircuit::load("circuits/recovery.iwk")?;
            let public = parse_public_words(include_bytes!("../../fixtures/recovery/public.bin"))?;
            let private = include_bytes!("../../fixtures/recovery/private.bin");
            let compiled = Self::compile(kernel)?;
            let c = &compiled.circuit;
            let layout = &compiled.layout;
            let mut word = PhaseBuffer::zeroed_field(outer::WORD_LEN);
            compiled.masks.fill_masks_from_seed(&mut word, seed);
            write_private(c, &public, private, F128::words_mut(&mut word))?;
            let pads = InnerPads::from_seed(c.packet_log as usize, seed);
            layout.write_inner_pads(&pads, &mut word);
            let helpers = bridge::Helpers::commit(seed, layout, &pads, &mut word);
            let packed = pack_witness_f128(&public);
            let mut channel = ChainedChannel::new(blake3::derive_key("audit inner", seed));
            let inner = prove_inner(
                c,
                WitnessView::committed(&word, &packed),
                &pads,
                INNER,
                &mut channel,
            );
            let (claim, _) = bridge::prove(
                c,
                layout,
                &packed,
                &inner.proof.wire(&inner.chals),
                inner.q_full,
                &pads,
                helpers,
                &mut channel,
            )?;
            assert_eq!(crate::field::dot(&claim.q, &word), claim.target);
            // Derive addresses directly from the odd prefixes and terminal
            // slots, independently of the allocator's run iterator.
            let mut stream = crate::blinding::BlindingStream::outer(seed);
            let counts = outer::MaskSchedule::COUNTS;
            let expected = (0..outer::WORD_LEN).filter(|&i| {
                let d = i.trailing_zeros() as usize;
                d >= counts.len() || i >> (d + 1) < counts[d]
            });
            let mut marked = compiled.masks.marked_addresses();
            for i in expected {
                assert_eq!(marked.next(), Some(i));
                assert_eq!(word[i], stream.next_field(), "mask placement at {i}");
                assert_eq!(claim.q[i], F128::ZERO, "claim reads mask at {i}");
            }
            assert_eq!(marked.next(), None);
            Ok(claim.q)
        }
    }

    #[test]
    fn domain_seed_matches_fixture() {
        let hex = include_str!("../../fixtures/recovery/kernel.blake3").trim();
        let mut kernel = [0u8; 32];
        for (i, dst) in kernel.iter_mut().enumerate() {
            *dst = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap();
        }
        let setup = generate_setup().unwrap();
        assert!(domain_from_setup(&kernel, &[0u8; 1]).is_none());
        let domain = domain_from_setup(&kernel, &setup).unwrap();
        let line = format!("domain {}", blake3::Hash::from_bytes(domain));
        assert_eq!(line, VECTOR.lines().nth(1).unwrap());
    }

    #[test]
    fn fixed_frame_precedes_public_absorption() {
        const LEN: usize = TAIL_START + (MAX_PROOF_BYTES - TAIL_START) % 32;
        let mut bytes = [0u8; LEN];
        let public = [1u64; 26];
        struct PrefixOracle<'a>(&'a mut usize);
        impl crate::compression::CompressionOracle for PrefixOracle<'_> {
            fn compress_cv(
                &mut self,
                _: &[u32; 8],
                block: &[u32; 16],
                i: u64,
                n: u32,
                f: u32,
            ) -> [u32; 8] {
                assert_eq!((i, n, f), (0, 64, crate::transcript::FLAGS_FS_ABSORB));
                assert!(block.chunks_exact(2).all(|v| v == [1, 0]));
                *self.0 += 1;
                [0; 8]
            }

            fn compress_xof(
                &mut self,
                _: &[u32; 8],
                _: &[u32; 16],
                _: u64,
                _: u32,
                _: u32,
            ) -> [u32; 16] {
                panic!("unexpected XOF during public absorption")
            }
        }
        let reject = |ws: &[u64], proof: &[u8]| {
            let mut calls = 0;
            assert!(
                begin_with_oracle([0; 32], 26, ws, proof, 21, PrefixOracle(&mut calls)).is_err()
            );
            assert_eq!(calls, 0);
        };
        reject(&public, &bytes);
        bytes[..4].copy_from_slice(b"BAD0");
        reject(&public, &bytes);
        bytes[..4].copy_from_slice(MAGIC);
        reject(&public, &bytes[..LEN - 32]);
        reject(&public, &bytes[..LEN - 1]);
        reject(&public[..25], &bytes);
        reject(&[0; 26], &bytes);
        bytes[1922] = 42;
        let mut calls = 0;
        let (mut reader, _, frame) =
            begin_with_oracle([0; 32], 26, &public, &bytes, 21, PrefixOracle(&mut calls)).unwrap();
        assert_eq!(calls, 3);
        assert_eq!(frame.root[0], 42);
        assert_eq!(reader.take(LEN - TAIL_START).unwrap(), &bytes[TAIL_START..]);
        reader.finish().unwrap();
    }

    #[test]
    #[ignore = "needs the pinned circuits/recovery.iwk"]
    fn recovery_placement() -> Result<(), String> {
        let kernel = KernelCircuit::load("circuits/recovery.iwk")?;

        use crate::r1cs::WitnessGenerator;
        let public = parse_public_words(include_bytes!("../../fixtures/recovery/public.bin"))?;
        let private = include_bytes!("../../fixtures/recovery/private.bin");
        let seed = [42; 32];
        let pads = InnerPads::from_seed(kernel.layout().packet_log as usize, &seed);
        let prove = |c: &CircuitLayout, w: WitnessView<'_>| {
            let mut ch = ChainedChannel::new(seed);
            prove_inner(c, w, &pads, InnerPowConfig::NONE, &mut ch)
        };

        // Evaluate the original artifact before consuming it. This also warms
        // any cached absolute copy addresses that relocation must invalidate.
        let old = kernel.layout();
        let n = outer::WORD_LEN;
        let mut pairs = vec![F128::ZERO; n];
        kernel.fill(&public, private, F128::words_mut(&mut pairs))?;
        let reference = prove(old, WitnessView::dense(&pairs));
        let old_groups = old.groups.clone();
        let mut copies = Vec::new();
        old.ports.visit_words(|w| copies.push(w));

        let kernel = RecoveryCircuit::compile(kernel)?;

        let layout = &kernel.layout;
        let c = &kernel.circuit;
        let masks = &kernel.masks;
        let mut word = vec![F128::ZERO; n];
        masks.fill_masks_from_seed(&mut word, &seed);
        let expected_masks: Vec<_> = masks.marked_addresses().map(|i| (i, word[i])).collect();
        write_private(c, &public, private, F128::words_mut(&mut word))?;
        layout.write_inner_pads(&pads, &mut word);
        bridge::Helpers::commit(&seed, layout, &pads, &mut word);
        for (i, expected) in expected_masks {
            assert_eq!(word[i], expected, "overwritten mask {i}");
        }
        let prefix = pack_witness_f128(&public);
        let placed = prove(c, WitnessView::committed(&word, &prefix));
        assert_eq!(placed.proof, reference.proof);
        assert_eq!(placed.chals, reference.chals);
        assert_eq!(placed.v_final_honest, reference.v_final_honest);
        assert_eq!(
            &placed.q_full[..prefix.len()],
            &reference.q_full[..prefix.len()]
        );
        let mut table = vec![n; n];
        let mut active = vec![false; n];
        let mut count = 0;
        let mut heads = Vec::new();
        let mut full = 0;
        assert_eq!(c.groups.len(), 139);
        for (g, old) in c.groups.iter().zip(&old_groups) {
            let chip = &c.defs[g.chip_idx];
            let stride = chip.word_stride() / 2;
            assert_eq!(g.word_base / 2 % stride, 1);
            for f in 0..g.invocations {
                let first = g.word_base / 2 + f * stride;
                let used = chip.used_words.div_ceil(2);
                if used == stride {
                    full += 1;
                } else {
                    // This is a property of the pinned placement only.
                    // Some candidate intervals contain several masks.
                    heads.push(first - 1);
                    assert!((first..first - 1 + stride).all(|j| !masks.is_marked(j)));
                }
                for p in 0..used {
                    let i = old.word_base / 2 + f * stride + p;
                    let j = first + p;
                    assert_eq!(table[i], n);
                    assert!(!active[j] && j >= 2 * masks.block_size() && !masks.is_marked(j));
                    table[i] = j;
                    active[j] = true;
                    assert_eq!(word[j], pairs[i]);
                    assert_eq!(placed.q_full[j], reference.q_full[i]);
                    count += 1;
                }
            }
        }
        assert_eq!(count, 981904);
        assert_eq!((full, heads.len()), (1, 4527));
        // The first sixteen intervals use stride 16. The rest of the
        // dense portion of the mask schedule uses stride 256.
        let start = 2 * masks.block_size();
        assert_eq!(
            active[start..start + 256].iter().filter(|&&v| v).count(),
            199
        );
        let dense_end = masks.runs.iter().find(|r| r.log_stride == 8).unwrap().end;
        for i in start..dense_end {
            let stride = if i < start + 256 { 16 } else { 256 };
            assert_eq!(masks.is_marked(i), i % stride == 0);
            if i >= start + 256 {
                assert_eq!(active[i], i % stride != 0, "dense segment at {i}");
            }
        }
        for j in prefix.len()..n {
            if !active[j] {
                assert_eq!(placed.q_full[j], F128::ZERO);
            }
        }
        let mut copies = copies.into_iter();
        c.ports.visit_words(|w| {
            let old = copies.next().unwrap() as usize;
            let new = if old < c.public_words {
                old
            } else {
                table[old / 2] * 2 + old % 2
            };
            assert_eq!(w as usize, new);
        });
        assert_eq!(copies.next(), None);
        table.extend([layout.addr_pad_a, layout.addr_pad_b]);
        table.extend(layout.addr_pad_frob);
        table.extend(layout.helpers);
        table.extend(layout.addr_pad_skip);
        for &(a, b) in &layout.addr_pad_sumcheck {
            table.extend([a, b]);
        }
        assert_eq!(table.len(), n + 117);
        let mut extras = vec![false; n];
        for &i in &table[n..] {
            assert!(i >= 2 * masks.block_size() && !active[i] && !masks.is_marked(i));
            assert!(!std::mem::replace(&mut extras[i], true));
        }
        let mut kinds = [0; 3];
        for head in heads {
            assert!(!active[head]);
            kinds[if masks.is_marked(head) {
                0
            } else if extras[head] {
                1
            } else {
                2
            }] += 1;
        }
        let expected = [691, 76, 3760];
        assert_eq!(kinds, expected);
        for i in 0..n {
            if !active[i] && !extras[i] && !masks.is_marked(i) {
                assert_eq!(word[i], F128::ZERO, "unused slot {i}");
            }
        }
        // Check all constraints with masks, pads and helpers in place.
        // The standalone checker reads the public input from its prefix.
        word[..prefix.len()].copy_from_slice(&prefix);
        c.check_satisfies(&public, F128::words(&word))?;
        if let Some(path) = std::env::var_os("JOINSPLIT_PLACEMENT") {
            let bytes: Vec<_> = table
                .into_iter()
                .flat_map(|j| u32::try_from(j).unwrap().to_le_bytes())
                .collect();
            std::fs::write(path, bytes).map_err(|e| e.to_string())?;
        }
        Ok(())
    }

    #[test]
    #[ignore = "needs the pinned circuits/recovery.bin"]
    fn recovery_vector() -> Result<(), String> {
        let kernel = KernelCircuit::load_recovery("circuits/recovery.bin")?;
        let public = parse_public_words(include_bytes!("../../fixtures/recovery/public.bin"))?;
        let private = include_bytes!("../../fixtures/recovery/private.bin");
        let setup = generate_setup().unwrap();
        let kernel = RecoveryCircuit::compile(kernel)?;
        assert!(RecoveryKey::new(&kernel, &[0u8; 1]).is_err());
        let key = RecoveryKey::new(&kernel, &setup)?;
        assert_eq!(key.outer.masks.total_masks, 2696);
        assert_eq!(key.outer.masks.terminal_len(), outer::TERMINAL);
        let masks = key.outer.masks;
        let prefix = 2 * masks.block_size();
        let private_count: usize = key
            .circuit
            .groups
            .iter()
            .map(|g| g.invocations * key.circuit.defs[g.chip_idx].used_words.div_ceil(2))
            .sum();
        let outside = (prefix..masks.word_len())
            .filter(|&i| masks.is_marked(i))
            .count();
        assert_eq!((prefix, private_count, outside), (16_384, 981_904, 693));
        assert_eq!(
            masks.word_len() - prefix - outside - private_count - 114 - key.layout.helpers.len(),
            49_478
        );
        let prover = key.prover(8)?;
        let (mut proof, _) = prover
            .pool
            .install(|| key.run(&public, private, &[0x5a; 32]))?;
        assert_eq!(&proof[..4], MAGIC);
        let vector = format!(
            "bytes {}\ndomain {}\nBLAKE3 {}\n",
            proof.len(),
            blake3::Hash::from_bytes(key.domain_seed()),
            blake3::hash(&proof)
        );
        assert_eq!(vector, VECTOR);
        key.verify(&public, &proof)?;
        crate::composition::build_qos_pool(1).install(|| key.verify(&public, &proof))?;
        // The verifier accepts exactly one format. Vary every byte of its tag.
        let mut wrong_tag = proof.clone();
        for (i, &expected) in MAGIC.iter().enumerate() {
            for byte in u8::MIN..=u8::MAX {
                if byte != expected {
                    wrong_tag[i] = byte;
                    assert!(key.verify(&public, &wrong_tag).is_err());
                }
            }
            wrong_tag[i] = expected;
        }
        let mut padded = proof.clone();
        padded.extend([0; 32]);
        assert!(key.verify(&public, &padded).is_err());
        // Caller-supplied public data and setup, never proof-selected.
        let mut other = public.clone();
        *other.last_mut().unwrap() ^= 1;
        assert!(key.verify(&other, &proof).is_err());
        assert!(key.verify(&public[1..], &proof).is_err());

        // Magic, inner, bridge, root, anchor, mask, polynomial, slope,
        // fresh endpoints, fold nonce, later links, terminal and path.
        let root = 1922;
        let anchor = root + 32;
        let mu = anchor + outer::STAGES[0].anchors * 16;
        let round = mu + 18;
        let slope = round + 32;
        let pair = slope + outer::STAGES[0].anchors * 16;
        let end = proof.len();
        for at in [
            0,
            4,
            root - 1,
            root,
            anchor,
            mu,
            round,
            slope,
            pair,
            pair + 2 * outer::STAGES[0].fresh[0] * 16,
            3250,
            9000,
            22000,
            30500,
            41000,
            45000,
            end - 10500,
            end - 7500,
            end - 1,
        ] {
            proof[at] ^= 1;
            assert!(
                key.verify(&public, &proof).is_err(),
                "accepted mutation at {at}"
            );
            proof[at] ^= 1;
        }
        for at in [0, 3, 4, root - 1, anchor, round, pair, end / 2, end - 1] {
            assert!(key.verify(&public, &proof[..at]).is_err());
        }
        proof.push(0);
        assert!(key.verify(&public, &proof).is_err());
        Ok(())
    }
}

#[cfg(all(test, feature = "merkle-bench"))]
mod merkle_bench;
