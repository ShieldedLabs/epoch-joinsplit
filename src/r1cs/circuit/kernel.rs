//! Stream the reference IWK1 file, hashing the bytes that are decoded.
//! The step planner joins independent operations within a frame.

mod packed;
mod program;

use super::{
    BitRun, ChipDef, ChipGroup, CircuitLayout, FrameProgram, Invocations, PatternIds, PortTable,
    index_copy_shapes,
};
use crate::r1cs::stored_matrix::{Matrix, SideJobs, StoredCsr};
use std::fs;
use std::io::{BufRead, BufReader, Read};
use std::path::Path;

/// Hash the exact stream consumed by the IWK1 decoder.
struct HashingReader<R> {
    input: R,
    hash: blake3::Hasher,
}

impl<R: Read> Read for HashingReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let n = self.input.read(buf)?;
        self.hash.update(&buf[..n]);
        Ok(n)
    }
}

pub(in crate::r1cs) struct Reader<'a> {
    input: Box<dyn BufRead + 'a>,
    remaining: usize,
}

impl ChipDef {
    fn new(
        name: String,
        (used_words, word_stride_log, packet_log): (usize, u32, u32),
        [local_a, local_b, local_c]: [StoredCsr; 3],
        program: std::sync::Arc<FrameProgram>,
    ) -> Self {
        Self {
            name,
            used_words,
            word_stride_log,
            packet_log,
            local_a,
            local_b,
            local_c,
            program,
        }
    }
}

impl<'a> Reader<'a> {
    #[cfg(test)]
    fn new(bytes: &'a [u8]) -> Self {
        Self {
            input: Box::new(bytes),
            remaining: bytes.len(),
        }
    }

    fn read(&mut self, out: &mut [u8]) -> Result<(), String> {
        self.remaining = self
            .remaining
            .checked_sub(out.len())
            .ok_or("truncated circuit")?;
        self.input.read_exact(out).map_err(|e| e.to_string())
    }

    fn at_end(&mut self) -> Result<bool, String> {
        Ok(self.remaining == 0 && self.input.fill_buf().map_err(|e| e.to_string())?.is_empty())
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], String> {
        let mut b = [0; N];
        self.read(&mut b)?;
        Ok(b)
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.array::<1>()?[0])
    }
    pub(in crate::r1cs) fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.array()?))
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.array()?))
    }
    fn string(&mut self) -> Result<String, String> {
        let n = self.u32()? as usize;
        if n > self.remaining {
            return Err("truncated circuit string".into());
        }
        let mut b = vec![0; n];
        self.read(&mut b)?;
        String::from_utf8(b).map_err(|e| e.to_string())
    }
    pub(in crate::r1cs) fn vector_len(&mut self) -> Result<usize, String> {
        let n = self.u32()? as usize;
        if n > self.remaining / 4 {
            return Err("truncated circuit vector".into());
        }
        Ok(n)
    }
    pub(in crate::r1cs) fn extend_u32s(
        &mut self,
        mut n: usize,
        dest: &mut impl Extend<u32>,
    ) -> Result<(), String> {
        if n > self.remaining / 4 {
            return Err("truncated circuit".into());
        }
        while n > 0 {
            let (words, _) = self
                .input
                .fill_buf()
                .map_err(|e| e.to_string())?
                .as_chunks::<4>();
            let whole = words.len().min(n);
            if whole == 0 {
                // A value split between two buffers.
                dest.extend([self.u32()?]);
                n -= 1;
            } else {
                dest.extend(words[..whole].iter().copied().map(u32::from_le_bytes));
                self.input.consume(4 * whole);
                self.remaining -= 4 * whole;
                n -= whole;
            }
        }
        Ok(())
    }
    fn u32_vec(&mut self) -> Result<Vec<u32>, String> {
        let n = self.vector_len()?;
        let mut out = Vec::with_capacity(n);
        self.extend_u32s(n, &mut out)?;
        Ok(out)
    }

    /// The export already specifies the order and packing of all copy
    /// equations. Only the word addresses need relocation.
    fn ports(&mut self) -> Result<PortTable, String> {
        let mut ports = PortTable::default();
        let mut patterns = PatternIds::default();
        let mut shape = Vec::new();
        let program = &mut ports.literal;
        for _ in 0..self.u32()? {
            let mask = self.u64()?;
            let start = program.addresses.len();
            let n = self.vector_len()?;
            self.extend_u32s(n, &mut program.addresses)?;
            shape.clear();
            for _ in 0..self.u32()? {
                program.addresses.push(self.u32()?);
                let [src, dst, len, _] = self.array()?;
                if u16::from(src.max(dst)) + u16::from(len) > 64 {
                    return Err("copy run exceeds word or packet".into());
                }
                shape.push([src, dst, len]);
            }
            program
                .push(start, mask, patterns.intern(&shape))
                .ok_or("too many copy addresses")?;
        }
        ports.patterns = patterns.finish();
        Ok(ports)
    }
}

/// Verifier-selected standalone program with its artifact-bound transcript identity.
pub struct KernelCircuit {
    layout: CircuitLayout,
    digest: [u8; 32],
}

impl KernelCircuit {
    /// Stream the reference IWK1 export and compile matrix sides in the
    /// selected Rayon pool. For deployment use [Self::load_recovery].
    pub fn load(path: impl AsRef<Path>) -> Result<Self, String> {
        let file = fs::File::open(path).map_err(|e| e.to_string())?;
        let len = usize::try_from(file.metadata().map_err(|e| e.to_string())?.len())
            .map_err(|e| e.to_string())?;
        Self::read_from(file, len, 1 << 20)
    }

    /// Decode `len` bytes of `file`, read into buffers of `leaf` bytes. An input of any
    /// other length is rejected.
    fn read_from(file: impl Read, len: usize, leaf: usize) -> Result<Self, String> {
        let mut source = HashingReader {
            input: file,
            hash: blake3::Hasher::new(),
        };
        let layout = CircuitLayout::decode(Reader {
            input: Box::new(BufReader::with_capacity(leaf, &mut source)),
            remaining: len,
        })?;
        Ok(Self {
            layout,
            digest: *source.hash.finalize().as_bytes(),
        })
    }

    pub(crate) fn into_layout(self) -> CircuitLayout {
        self.layout
    }

    pub fn layout(&self) -> &CircuitLayout {
        &self.layout
    }
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
}

impl CircuitLayout {
    pub fn load_kernel(path: impl AsRef<Path>) -> Result<Self, String> {
        Ok(KernelCircuit::load(path)?.layout)
    }

    /// The layout of the IWK1 circuit that `r` reads.
    fn decode(mut r: Reader<'_>) -> Result<Self, String> {
        if &r.array::<4>()? != b"IWK1" {
            return Err("expected standalone IWK1 circuit".into());
        }
        let pending = std::sync::atomic::AtomicUsize::new(0);
        rayon::in_place_scope(|scope| {
            Self::read(
                r,
                &SideJobs {
                    scope,
                    pending: &pending,
                },
            )
        })
    }

    fn read_def(r: &mut Reader<'_>, jobs: &SideJobs<'_, '_>) -> Result<ChipDef, String> {
        let name = r.string()?;
        let used_words = r.u32()? as usize;
        let word_stride_log = r.u32()?;
        let packet_log = r.u32()?;
        let input_bits = r.u32()? as usize;
        let local_bits = r.u32()? as usize;
        let priv_slots = r.u32()? as usize;
        let rows = 64usize
            .checked_shl(packet_log)
            .filter(|&n| n != 0)
            .ok_or("packet domain too large")?;
        let local_a = jobs.compile(Matrix::read(r, rows)?);
        let b = Matrix::read(r, rows)?;
        let local_c = jobs.compile(Matrix::read(r, rows)?);
        let program = r.program(&b, input_bits, local_bits, priv_slots)?;
        Ok(ChipDef::new(
            name,
            (used_words, word_stride_log, packet_log),
            [local_a, jobs.compile(b), local_c],
            program.into(),
        ))
    }

    fn read(mut r: Reader<'_>, jobs: &SideJobs<'_, '_>) -> Result<Self, String> {
        let public_words = r.u32()? as usize;
        let word_log = r.u32()?;
        let packet_log = r.u32()?;
        let port_log = r.u32()?;
        let whole_ports = r.u32()? as usize;
        let run_ports = r.u32()? as usize;
        let scalar_copy_eq = r.u32()? as usize;

        let num_defs = r.u32()? as usize;
        if num_defs > r.remaining {
            return Err("truncated circuit".into());
        }
        let defs = (0..num_defs)
            .map(|_| Self::read_def(&mut r, jobs))
            .collect::<Result<_, _>>()?;
        let group_map_len = r.u32()? as usize;
        let mut group_of_chip = Vec::with_capacity(group_map_len);
        for _ in 0..group_map_len {
            let v = r.u32()?;
            group_of_chip.push(if v == u32::MAX {
                None
            } else {
                Some(v as usize)
            });
        }

        let num_groups = r.u32()? as usize;
        let mut groups = Vec::with_capacity(num_groups);
        for _ in 0..num_groups {
            groups.push(ChipGroup {
                chip_idx: r.u32()? as usize,
                invocations: r.u32()? as usize,
                word_base: r.u32()? as usize,
                packet_base: r.u32()? as usize,
            });
        }

        let layout = Self {
            public_words,
            word_log,
            packet_log,
            port_log,
            whole_ports,
            run_ports,
            scalar_copy_eq,
            defs,
            group_of_chip,
            groups,
            nodes: Invocations::read(&mut r)?,
            ports: PortTable::default(),
            extra_copy_shapes: Vec::new(),
        };
        let mut ports = r.ports()?;
        if !r.at_end()? {
            return Err("trailing circuit bytes".into());
        }

        if let Some(walk) = crate::r1cs::copy_walk::compile(&layout, &ports.literal) {
            let tuple = |r: BitRun| (r.word, r.src_bit, r.dst_lane, r.len);
            let mut batch = 0;
            for (i, raw) in ports.iter().enumerate() {
                let port = walk.port(i, &mut batch, &ports.patterns);
                if port.const_mask != raw.const_mask
                    || port.words != raw.words
                    || !port.runs.iter().map(tuple).eq(raw.runs.iter().map(tuple))
                {
                    return Err("copy program disagrees with exported port".into());
                }
            }
            ports = PortTable::generated(walk, ports.patterns);
        }
        Ok(layout.with_ports(ports))
    }

    fn with_ports(mut self, mut ports: PortTable) -> Self {
        self.extra_copy_shapes = index_copy_shapes(&mut ports);
        if let Some(walk) = &mut ports.walk {
            walk.build_columns(&ports.patterns);
        }
        self.ports = ports;
        self
    }
}

#[cfg(test)]
mod tests;
