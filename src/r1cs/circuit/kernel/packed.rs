//! Deployment image of the pinned Recovery circuit. The source identity
//! stays in the transcript. Authenticate the image before interpreting it.
use super::*;
use crate::r1cs::stored_matrix::Side;
use bincode::Options;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::sync::Arc;

const SOURCE: &str = include_str!("../../../../fixtures/recovery/kernel.blake3");
const PIN: &str = include_str!("../../../../fixtures/recovery/packed.blake3");

#[derive(Serialize, Deserialize)]
struct Image<T> {
    source: [u8; 32],
    public_words: usize,
    word_log: u32,
    packet_log: u32,
    port_log: u32,
    whole_ports: usize,
    run_ports: usize,
    scalar_copy_eq: usize,
    group_of_chip: Vec<Option<usize>>,
    groups: Vec<ChipGroup>,
    nodes: Invocations,
    templates: Vec<T>,
    chips: Vec<(String, usize, T)>,
}

fn codec() -> impl Options {
    bincode::DefaultOptions::new().with_fixint_encoding()
}

fn encode<T: Serialize>(value: T) -> Vec<u8> {
    miniz_oxide::deflate::compress_to_vec(&codec().serialize(&value).unwrap(), 5)
}

fn decode<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    let raw = miniz_oxide::inflate::decompress_to_vec_with_limit(bytes, 32 << 20)
        .map_err(|_| "bad circuit block")?;
    codec().deserialize(&raw).map_err(|e| e.to_string())
}

fn lookups(steps: &mut [Step]) -> impl Iterator<Item = &mut FastAffineTable> {
    steps.iter_mut().flat_map(|step| match step {
        Step::AffineLookup(tables) => tables.as_mut_slice(),
        _ => &mut [],
    })
}

// Locate the materialization gates in B once at export. Only elide
// coefficient masks if the packed columns recover them exactly.
fn bindings(b: &StoredCsr, steps: &mut [Step]) -> Result<Vec<usize>, String> {
    let mut tables = lookups(steps).peekable();
    if tables.peek().is_none() {
        return Ok(vec![]);
    }
    let (offsets, pins) = b.decode();
    let mut gates = offsets.windows(2).enumerate();
    let mut starts = Vec::new();
    for table in tables {
        let (first, _) = gates
            .find(|(_, bounds)| {
                pins[bounds[0] as usize..bounds[1] as usize].last() == Some(&table.out_pin)
            })
            .ok_or("missing materialization gate")?;
        if b.forward().lookup(first, table) != table.bit_masks {
            return Err(format!("inconsistent B lookup at {}", table.out_pin));
        }
        table.bit_masks = Vec::new();
        starts.push(first);
    }
    Ok(starts)
}

impl KernelCircuit {
    /// Offline only. The reference loader checked the serialized ports
    /// against the wiring generated from this invocation tree.
    pub fn pack_recovery(self) -> Result<Vec<u8>, String> {
        let c = self.layout;
        if blake3::Hash::from_bytes(self.digest).to_hex().as_str() != SOURCE.trim()
            || c.ports.walk.is_none()
        {
            return Err("expected canonical Recovery circuit and copy wiring".into());
        }
        let blocks = c
            .defs
            .into_par_iter()
            .map(|d| {
                let mut steps = d.steps;
                let starts = bindings(&d.local_b, &mut steps)?;
                let head = DefHead {
                    name: String::new(),
                    is_blake3: d.is_blake3,
                    is_blake3_xof: d.is_blake3_xof,
                    used_words: d.used_words,
                    word_stride_log: d.word_stride_log,
                    packet_log: d.packet_log,
                    input_bits: d.input_bits,
                    local_bits: d.local_bits,
                    priv_slots: d.priv_slots,
                    priv_slot_bits: d.priv_slot_bits,
                    output_start_pin: d.output_start_pin,
                    output_pins: d.output_pins,
                    output: d.output,
                    calls: d.calls,
                };
                let template = encode((
                    head,
                    d.local_a.compiled(),
                    d.local_c.compiled(),
                    steps,
                    starts,
                ));
                Ok((d.name, template, encode(d.local_b.compiled())))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let mut templates = Vec::new();
        let mut chips = Vec::new();
        for (name, template, b) in blocks {
            let index = templates
                .iter()
                .position(|t| *t == template)
                .unwrap_or_else(|| {
                    templates.push(template);
                    templates.len() - 1
                });
            chips.push((name, index, b));
        }
        let image = Image {
            source: self.digest,
            public_words: c.public_words,
            word_log: c.word_log,
            packet_log: c.packet_log,
            port_log: c.port_log,
            whole_ports: c.whole_ports,
            run_ports: c.run_ports,
            scalar_copy_eq: c.scalar_copy_eq,
            group_of_chip: c.group_of_chip,
            groups: c.groups,
            nodes: c.nodes,
            templates,
            chips,
        };
        let bytes = codec().serialize(&image).map_err(|e| e.to_string())?;
        authenticate(&bytes)?;
        Ok(bytes)
    }

    /// Load only the reviewed deployment image. Its bytes must match the
    /// compiled-in pin before decoding any lengths or indexing any tables.
    pub fn load_recovery(path: impl AsRef<Path>) -> Result<Self, String> {
        let file = fs::File::open(path).map_err(|e| e.to_string())?;
        let len = file.metadata().map_err(|e| e.to_string())?.len();
        if len > 64 << 20 {
            return Err("oversized Recovery image".into());
        }
        let mut bytes = Vec::with_capacity(len as usize + 1);
        file.take(len + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        Self::from_packed(&bytes)
    }

    fn from_packed(bytes: &[u8]) -> Result<Self, String> {
        authenticate(bytes)?;
        let image: Image<&[u8]> = codec().deserialize(bytes).map_err(|e| e.to_string())?;
        if blake3::Hash::from_bytes(image.source).to_hex().as_str() != SOURCE.trim() {
            return Err("stale Recovery image".into());
        }
        image.compile()
    }
}

fn authenticate(bytes: &[u8]) -> Result<(), String> {
    let hash = blake3::Hasher::new().update_rayon(bytes).finalize();
    if hash.to_hex().as_str() != PIN.trim() {
        return Err(format!("Recovery deployment digest mismatch ({hash})"));
    }
    Ok(())
}

type Template = (DefHead, Side, Side, Vec<Step>, Vec<usize>);

impl Image<&[u8]> {
    fn compile(self) -> Result<KernelCircuit, String> {
        let templates = self
            .templates
            .par_iter()
            .map(|block| {
                let (head, a, c, steps, starts): Template = decode(block)?;
                Ok(Arc::new((
                    head,
                    StoredCsr::from_side(a),
                    StoredCsr::from_side(c),
                    steps,
                    starts,
                )))
            })
            .collect::<Result<Vec<_>, String>>()?;
        // Only the repeated templates need copies of their witness plans.
        let chips: Vec<_> = self
            .chips
            .into_iter()
            .map(|(name, i, b)| (name, templates[i].clone(), b))
            .collect();
        drop(templates);
        let (heads, programs): (Vec<_>, Vec<_>) = chips
            .into_iter()
            .map(|(name, template, b)| {
                let (mut head, a, c, steps, starts) = Arc::unwrap_or_clone(template);
                head.name = name;
                (head, (a, b, c, steps, starts))
            })
            .unzip();
        let (bodies, wiring) = rayon::join(
            || {
                programs
                    .into_par_iter()
                    .map(|(local_a, block, local_c, mut steps, starts)| {
                        let local_b = StoredCsr::from_side(decode(block)?);
                        for (table, first) in lookups(&mut steps).zip(starts) {
                            table.bit_masks = local_b.forward().lookup(first, table);
                        }
                        Ok(DefBody {
                            local_a,
                            local_b,
                            local_c,
                            steps,
                        })
                    })
                    .collect::<Result<Vec<_>, String>>()
            },
            || {
                let shape = CopyShape {
                    defs: &heads,
                    nodes: &self.nodes,
                    groups: &self.groups,
                    group_of_chip: &self.group_of_chip,
                    whole_ports: self.whole_ports,
                };
                let mut ports =
                    crate::r1cs::copy_walk::compile(&shape, self.whole_ports + self.run_ports)?;
                let extra = index_copy_shapes(&mut ports);
                ports.walk.as_mut()?.build_columns(&ports.patterns);
                Some((ports, extra))
            },
        );
        let (ports, extra_copy_shapes) = wiring.ok_or("invalid Recovery copy wiring")?;
        let defs = heads
            .into_iter()
            .zip(bodies?)
            .map(|(head, body)| head.finish(body))
            .collect();
        Ok(KernelCircuit {
            digest: self.source,
            layout: CircuitLayout {
                public_words: self.public_words,
                word_log: self.word_log,
                packet_log: self.packet_log,
                port_log: self.port_log,
                whole_ports: self.whole_ports,
                run_ports: self.run_ports,
                scalar_copy_eq: self.scalar_copy_eq,
                group_of_chip: self.group_of_chip,
                groups: self.groups,
                nodes: self.nodes,
                defs,
                ports,
                extra_copy_shapes,
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::r1cs::WitnessGenerator;

    #[test]
    #[ignore = "run ./check prepare first"]
    fn packed_matches_export() -> Result<(), String> {
        let raw = KernelCircuit::load("circuits/recovery.iwk")?;
        let packed = KernelCircuit::load_recovery("circuits/recovery.bin")?;
        assert_eq!(packed.digest(), raw.digest());
        let (a, b) = (raw.layout(), packed.layout());
        assert_eq!(a.defs.len(), b.defs.len());
        assert_eq!(
            codec().serialize(&a.nodes).unwrap(),
            codec().serialize(&b.nodes).unwrap()
        );
        assert_eq!(
            codec().serialize(&a.groups).unwrap(),
            codec().serialize(&b.groups).unwrap()
        );
        assert_eq!(a.group_of_chip, b.group_of_chip);
        assert_eq!(a.extra_copy_shapes, b.extra_copy_shapes);
        for (x, y) in a.defs.iter().zip(&b.defs) {
            assert_eq!(x.name, y.name);
            for (left, right) in [
                (&x.local_a, &y.local_a),
                (&x.local_b, &y.local_b),
                (&x.local_c, &y.local_c),
            ] {
                assert!(
                    left.decode() == right.decode(),
                    "matrix mismatch in {}",
                    x.name
                );
            }
            assert!(
                codec().serialize(&x.steps).unwrap() == codec().serialize(&y.steps).unwrap(),
                "witness program mismatch in {}",
                x.name
            );
        }
        let run = |r: BitRun| (r.shared_shape, r.word, r.src_bit, r.dst_lane, r.len);
        assert_eq!(a.ports.iter().len(), b.ports.iter().len());
        for (x, y) in a.ports.iter().zip(b.ports.iter()) {
            assert_eq!(x.const_mask, y.const_mask);
            assert_eq!(x.words, y.words);
            assert!(x.runs.iter().map(run).eq(y.runs.iter().map(run)));
        }
        let public = crate::recovery::parse_public_words(include_bytes!(
            "../../../../fixtures/recovery/public.bin"
        ))?;
        let private = include_bytes!("../../../../fixtures/recovery/private.bin");
        let mut reference = vec![0; a.num_words()];
        let mut actual = vec![0; b.num_words()];
        raw.fill(&public, private, &mut reference)?;
        packed.fill(&public, private, &mut actual)?;
        assert!(reference == actual);
        let mut bytes = raw.pack_recovery()?;
        assert!(bytes == fs::read("circuits/recovery.bin").unwrap());
        assert!(KernelCircuit::from_packed(&bytes[..bytes.len() - 1]).is_err());
        bytes[0] ^= 1;
        assert!(KernelCircuit::from_packed(&bytes).is_err());
        bytes[0] ^= 1;
        bytes.push(0);
        assert!(KernelCircuit::from_packed(&bytes).is_err());
        Ok(())
    }

    #[test]
    fn refuses_unpinned_circuits() {
        let other = KernelCircuit::load("tests/fixtures/batch.iwk").unwrap();
        assert!(other.pack_recovery().is_err());
        assert!(KernelCircuit::from_packed(&[]).is_err());
    }
}
