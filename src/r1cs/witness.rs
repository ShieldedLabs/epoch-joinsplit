//! Witness generation for IWK1 kernels.
//!
//! Each invocation binds its public and private inputs, runs a chip's steps
//! and copies the returned bits back to its caller. Independent frame instances
//! can be filled in batches once the walk has computed their outputs.
//!
//! This module owns the layout and word operations. The frame interpreter is
//! in execution.rs, batching in deferred.rs and arithmetic hints in hints.rs.

mod deferred;
mod execution;
mod hints;

use crate::F128;
use crate::r1cs::circuit::{ArgSpan, Bus, ChipDef, CircuitLayout};
use deferred::Deferral;

/// Witness adapter for a verifier-selected relation. The algebraic prover
/// accepts the same public layout regardless of how private inputs are encoded.
pub trait WitnessGenerator: Sync {
    fn fill(&self, public: &[u64], private: &[u8], witness: &mut [u64]) -> Result<(), String>;
}

impl WitnessGenerator for super::circuit::KernelCircuit {
    fn fill(&self, public: &[u64], private: &[u8], witness: &mut [u64]) -> Result<(), String> {
        generate_kernel_witness_into(self.layout(), public, private, witness)
    }
}

/// Every frame uses its circuit address directly. The public input is
/// virtual when the backing word contains outer masks in the prefix.
#[derive(Clone, Copy)]
pub struct WitnessView<'a> {
    public: &'a [F128],
    pub(crate) values: &'a [F128],
}

impl<'a> WitnessView<'a> {
    /// Standalone IWK1 witnesses include the public prefix in the slice.
    pub fn dense(values: &'a [F128]) -> Self {
        Self {
            values,
            public: &[],
        }
    }

    pub(crate) fn committed(values: &'a [F128], public: &'a [F128]) -> Self {
        Self { values, public }
    }

    #[inline]
    pub fn pair(self, m: usize) -> F128 {
        if m < self.public.len() {
            self.public[m]
        } else {
            self.values[m]
        }
    }

    pub(crate) fn frame_words(self, base: usize, used: usize) -> &'a [u64] {
        debug_assert!(base >= 2 * self.public.len() || used == 0);
        &F128::words(self.values)[base..base + used]
    }
}

/// Pack `2 * N` 64-bit witness words into `N` `F128` elements (`lo = w[2*m], hi = w[2*m + 1]`).
pub fn pack_witness_f128(witness: &[u64]) -> Vec<F128> {
    assert_eq!(witness.len() & 1, 0);
    let n = witness.len() / 2;
    let mut out = Vec::with_capacity(n);
    let mut m = 0usize;
    while m < n {
        out.push(F128::new(witness[2 * m], witness[2 * m + 1]));
        m += 1;
    }
    out
}

/// Standalone evaluation of the exported relation, including its public input.
pub fn generate_kernel_witness_into(
    circuit: &CircuitLayout,
    public: &[u64],
    private: &[u8],
    witness: &mut [u64],
) -> Result<(), String> {
    witness.fill(0);
    write_private(circuit, public, private, witness)?;
    witness[..public.len()].copy_from_slice(public);
    Ok(())
}

/// Shared traversal state. Each invocation owns only its private slots and position.
struct FrameWriter<'a> {
    circuit: &'a CircuitLayout,
    private: &'a [u8],
    unit: u64,
    deferred: Deferral<'a>,
}

impl<'a> FrameWriter<'a> {
    fn frame(&self, node_idx: usize) -> usize {
        let node = self.circuit.nodes.frame(node_idx);
        let group = &self.circuit.groups[self.circuit.group_of_chip[node.chip_idx].unwrap()];
        group.word_base + node.inv_idx * self.circuit.defs[node.chip_idx].word_stride()
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let (bytes, rest) = self.private.split_at_checked(n).ok_or_else(|| {
            format!(
                "private stream underflow: requested {n} bytes, {} left",
                self.private.len()
            )
        })?;
        self.private = rest;
        Ok(bytes)
    }
}

/// A newly allocated committed word already has zeros in every live frame.
/// The caller may populate the disjoint mask slots before this walk.
pub(crate) fn write_private(
    circuit: &CircuitLayout,
    public: &[u64],
    private: &[u8],
    witness: &mut [u64],
) -> Result<(), String> {
    if witness.len() != circuit.num_words()
        || public.len() != circuit.public_words
        || public.is_empty()
        || public.len() > witness.len()
    {
        return Err("invalid witness dimensions".into());
    }
    let mut writer = FrameWriter {
        circuit,
        private,
        unit: public[0] & 1,
        deferred: Deferral::new(circuit),
    };
    let base = writer.frame(0);
    let n = circuit.defs[circuit.nodes.frame(0).chip_idx]
        .program
        .input_bits;
    if n.div_ceil(64) + 1 != circuit.public_words {
        return Err("standalone root input width does not match public word count".into());
    }
    let dst = &mut witness[base..base + n.div_ceil(64)];
    dst.copy_from_slice(&public[1..]);
    if n % 64 != 0 {
        dst[n / 64] &= (1 << (n % 64)) - 1;
    }
    writer.exec_node(0, witness, base)?;
    writer.deferred.finish(circuit, witness, writer.unit != 0)?;
    if !writer.private.is_empty() {
        return Err(format!(
            "private witness stream has {} trailing bytes",
            writer.private.len()
        ));
    }
    Ok(())
}

#[inline]
fn get_pin(unit: u64, witness: &[u64], w_base: usize, pin: u32) -> bool {
    if pin == 0 {
        unit != 0
    } else {
        let q = (pin - 1) as usize;
        ((witness[w_base + (q >> 6)] >> (q & 63)) & 1) != 0
    }
}

#[inline]
fn set_pin(witness: &mut [u64], w_base: usize, pin: u32, val: bool) {
    write_chunk(witness, w_base, pin, 1, u64::from(val));
}

#[inline]
fn eval_form(unit: u64, witness: &[u64], w_base: usize, form: &[u32]) -> bool {
    form.iter()
        .fold(false, |v, &p| v ^ get_pin(unit, witness, w_base, p))
}

#[inline]
fn copy_bit_span(
    witness: &mut [u64],
    src_base: usize,
    mut s_bit: usize,
    dst_base: usize,
    mut d_bit: usize,
    mut rem: usize,
) {
    // Preserve forward copy order for a select within the same frame.
    while rem > 0 {
        let s_off = s_bit & 63;
        let d_off = d_bit & 63;
        let take = rem.min(64 - s_off).min(64 - d_off);
        let val = witness[src_base + s_bit / 64] >> s_off;
        write_chunk(witness, dst_base, (d_bit + 1) as u32, take as u32, val);
        s_bit += take;
        d_bit += take;
        rem -= take;
    }
}

#[inline]
fn copy_priv_span(
    witness: &mut [u64],
    bytes: &[u8],
    mut s_bit: usize,
    dst_base: usize,
    mut d_bit: usize,
    mut rem: usize,
) {
    while rem > 0 {
        let byte = s_bit / 8;
        let offset = s_bit % 8;
        let (take, val) = if offset == 0 && rem >= 64 {
            (
                64,
                u64::from_le_bytes(bytes[byte..byte + 8].try_into().unwrap()),
            )
        } else {
            (rem.min(8 - offset), u64::from(bytes[byte] >> offset))
        };
        write_chunk(witness, dst_base, (d_bit + 1) as u32, take as u32, val);
        s_bit += take;
        d_bit += take;
        rem -= take;
    }
}

/// Pass returned witness bits to the caller or directly to another callee.
fn copy_output(
    witness: &mut [u64],
    unit: u64,
    chip: &ChipDef,
    base: usize,
    start: usize,
    len: usize,
    dst: usize,
    bit: usize,
) {
    if let Some(pin) = chip.output_span(start, len) {
        copy_bit_span(witness, base, (pin - 1) as usize, dst, bit, len);
    } else {
        copy_bus(
            witness,
            unit,
            &chip.program.output,
            base,
            start,
            len,
            dst,
            bit,
        );
    }
}

impl<'a> FrameWriter<'a> {
    fn bind_inputs(
        &mut self,
        node_idx: usize,
        w_base: usize,
        s_idx: usize,
        witness: &mut [u64],
        priv_slots: &mut [Option<&'a [u8]>],
        callee_base: usize,
    ) -> Result<(), String> {
        let unit = self.unit;
        let circuit = self.circuit;
        let node = circuit.nodes.frame(node_idx);
        let chip = &circuit.defs[node.chip_idx];
        let site = &chip.program.calls[s_idx];
        let child_node_idx = node.child_nodes[s_idx] as usize;
        let child_node = circuit.nodes.frame(child_node_idx);
        let callee = &circuit.defs[child_node.chip_idx];

        let mut dst_bit = 0usize;
        for sp in &site.arg_spans {
            match sp {
                ArgSpan::Fill { one, len } => {
                    // Frame inputs start zeroed.
                    let l = *len as usize;
                    if *one && unit != 0 {
                        for i in (0..l).step_by(64) {
                            write_chunk(
                                witness,
                                callee_base,
                                (dst_bit + i + 1) as u32,
                                (l - i).min(64) as u32,
                                u64::MAX,
                            );
                        }
                    }
                    dst_bit += l;
                }
                ArgSpan::Pins { start_pin, len } => {
                    let l = *len as usize;
                    copy_bit_span(
                        witness,
                        w_base,
                        (*start_pin - 1) as usize,
                        callee_base,
                        dst_bit,
                        l,
                    );
                    dst_bit += l;
                }
                ArgSpan::Priv {
                    slot,
                    start_bit,
                    len,
                } => {
                    let s = *slot as usize;
                    let bytes = match priv_slots[s] {
                        Some(b) => b,
                        None => {
                            let sb = chip.program.priv_slot_bits[s];
                            let slice = self.take(sb / 8)?;
                            priv_slots[s] = Some(slice);
                            slice
                        }
                    };
                    let l = *len as usize;
                    copy_priv_span(witness, bytes, *start_bit as usize, callee_base, dst_bit, l);
                    dst_bit += l;
                }
                ArgSpan::ChildOut {
                    call_idx,
                    start_bit,
                    len,
                } => {
                    let prev_node_idx = node.child_nodes[*call_idx as usize] as usize;
                    let prev_node = circuit.nodes.frame(prev_node_idx);
                    let prev_def = &circuit.defs[prev_node.chip_idx];
                    let l = *len as usize;
                    copy_output(
                        witness,
                        unit,
                        prev_def,
                        self.frame(prev_node_idx),
                        *start_bit as usize,
                        l,
                        callee_base,
                        dst_bit,
                    );
                    dst_bit += l;
                }
                ArgSpan::Bus(bus) => {
                    copy_bus(
                        witness,
                        unit,
                        bus,
                        w_base,
                        0,
                        bus.len(),
                        callee_base,
                        dst_bit,
                    );
                    dst_bit += bus.len();
                }
            }
        }
        debug_assert_eq!(dst_bit, callee.program.input_bits);
        Ok(())
    }
}

fn write_chunk(w: &mut [u64], base: usize, pin: u32, bits: u32, v: u64) {
    let bit = (pin - 1) as usize;
    let word = base + bit / 64;
    let offset = bit % 64;
    let mask = u64::MAX >> (64 - bits);
    w[word] = (w[word] & !(mask << offset)) | ((v & mask) << offset);
    if offset + bits as usize > 64 {
        let n = 64 - offset;
        w[word + 1] = (w[word + 1] & !(mask >> n)) | ((v & mask) >> n);
    }
}

fn read_integer(unit: u64, witness: &[u64], base: usize, bus: &Bus) -> num_bigint::BigUint {
    let limbs = (0..bus.len().div_ceil(64))
        .flat_map(|i| {
            let word = bus.word(i, witness, base, unit);
            [word as u32, (word >> 32) as u32]
        })
        .collect();
    num_bigint::BigUint::new(limbs)
}

fn write_integer(witness: &mut [u64], base: usize, pin: u32, width: u32, x: &num_bigint::BigUint) {
    write_digits(witness, base, pin, width, x.iter_u64_digits());
}

/// Whether `bus` reads none of the `len` pins from `out`. It may then be read a word at a
/// time while those pins are written: none of its bits waits for an earlier one.
#[inline]
fn apart(bus: &Bus, out: u32, len: usize) -> bool {
    bus.pins()
        .is_none_or(|(low, high)| high < out || low as usize >= out as usize + len)
}

/// Writes bits `start..start + len` of `bus`, read in the frame at `src_base`, to the bits
/// from `dst_bit` of the frame at `dst_base`.
#[inline]
fn copy_bus(
    witness: &mut [u64],
    unit: u64,
    bus: &Bus,
    src_base: usize,
    start: usize,
    len: usize,
    dst_base: usize,
    dst_bit: usize,
) {
    let end = start + len;
    let mut at = start;
    while at < end {
        let offset = at % 64;
        let take = (64 - offset).min(end - at);
        let value = bus.word(at / 64, witness, src_base, unit) >> offset;
        let pin = (dst_bit + at - start + 1) as u32;
        write_chunk(witness, dst_base, pin, take as u32, value);
        at += take;
    }
}

/// All four operations consume low bits first. Only the sum and difference
/// carry state between chunks. The empty bus is the optional mask of a sum.
#[derive(Clone, Copy)]
enum Gate<'a> {
    Copy(&'a Bus),
    Product(&'a Bus, &'a Bus),
    Sum(&'a Bus, &'a Bus, &'a Bus),
    Difference(&'a Bus, &'a Bus),
}

impl Gate<'_> {
    /// Returns the borrow for a difference.
    #[inline]
    fn write(self, w: &mut [u64], unit: u64, base: usize, out: u32) -> bool {
        let mut carry = 0u128;
        let mut add = |x: u64, y: u64, bits: u32| {
            let sum = x as u128 + y as u128 + carry;
            carry = sum >> bits;
            sum as u64
        };
        let mut borrow = false;
        match self {
            Self::Copy(x) => write_gate(w, unit, base, out, [x], |[x], _| x),
            Self::Product(x, y) => write_gate(w, unit, base, out, [x, y], |[x, y], _| x & y),
            Self::Sum(x, y, mask) if mask.is_empty() => {
                write_gate(w, unit, base, out, [x, y], |[x, y], bits| add(x, y, bits))
            }
            Self::Sum(x, y, mask) => {
                write_gate(w, unit, base, out, [x, y, mask], |[x, y, mask], bits| {
                    add(x, y, bits) ^ mask
                })
            }
            Self::Difference(x, y) => write_gate(w, unit, base, out, [x, y], |[x, y], bits| {
                // The second input may extend past the end of the first.
                let (diff, next) = x.borrowing_sub(y & (u64::MAX >> (64 - bits)), borrow);
                borrow = next;
                diff
            }),
        }
        borrow
    }
}

/// Read whole words only if no input can depend on a preceding output bit.
/// In the dependent case the same operation consumes a single bit at a time.
#[inline]
fn write_gate<const N: usize>(
    w: &mut [u64],
    unit: u64,
    base: usize,
    out: u32,
    inputs: [&Bus; N],
    mut apply: impl FnMut([u64; N], u32) -> u64,
) {
    let n = inputs[0].len();
    if inputs.iter().all(|x| x.len() >= n && apart(x, out, n)) {
        for (word, at) in (0..n).step_by(64).enumerate() {
            let bits = (n - at).min(64) as u32;
            let args = inputs.map(|x| x.word(word, w, base, unit));
            write_chunk(w, base, out + at as u32, bits, apply(args, bits));
        }
    } else {
        for i in 0..n {
            let args = inputs.map(|x| u64::from(eval_form(unit, w, base, &x.form(i))));
            set_pin(w, base, out + i as u32, apply(args, 1) & 1 != 0);
        }
    }
}

/// The integer on `bus` as limbs, if it fits in `N` of them.
#[inline]
fn read_limbs<const N: usize>(
    unit: u64,
    witness: &[u64],
    base: usize,
    bus: &Bus,
) -> Option<[u64; N]> {
    let mut limbs = [0; N];
    let used = limbs.get_mut(..bus.len().div_ceil(64))?;
    for (i, limb) in used.iter_mut().enumerate() {
        *limb = bus.word(i, witness, base, unit);
    }
    Some(limbs)
}

/// Writes the low `width` bits of the integer `limbs` from pin `pin`. Past its limbs the
/// integer is zero.
#[inline]
fn write_limbs(witness: &mut [u64], base: usize, pin: u32, width: u32, limbs: &[u64]) {
    write_digits(witness, base, pin, width, limbs.iter().copied());
}

#[inline]
fn write_digits(
    witness: &mut [u64],
    base: usize,
    pin: u32,
    width: u32,
    mut digits: impl Iterator<Item = u64>,
) {
    for i in (0..width).step_by(64) {
        let limb = digits.next().unwrap_or(0);
        write_chunk(witness, base, pin + i, (width - i).min(64), limb);
    }
}

#[cfg(test)]
mod tests;
