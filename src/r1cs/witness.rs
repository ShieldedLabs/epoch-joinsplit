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
use crate::r1cs::circuit::{ArgSpan, Bus, ChipDef, CircuitLayout, FrameNode};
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

/// Resolved once when entering a frame invocation.
#[derive(Clone, Copy)]
struct Frame<'a> {
    node: FrameNode<'a>,
    chip: &'a ChipDef,
    base: usize,
}

impl<'a> FrameWriter<'a> {
    fn frame(&self, i: usize) -> Frame<'a> {
        let node = self.circuit.nodes.frame(i);
        let chip = &self.circuit.defs[node.chip_idx];
        let group = &self.circuit.groups[self.circuit.group_of_chip[node.chip_idx].unwrap()];
        let base = group.word_base + node.inv_idx * chip.word_stride();
        Frame { node, chip, base }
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
    let root = writer.frame(0);
    let n = root.chip.program.input_bits;
    if n.div_ceil(64) + 1 != circuit.public_words {
        return Err("standalone root input width does not match public word count".into());
    }
    let dst = &mut witness[root.base..root.base + n.div_ceil(64)];
    dst.copy_from_slice(&public[1..]);
    if !n.is_multiple_of(64) {
        dst[n / 64] &= (1 << (n % 64)) - 1;
    }
    writer.exec_node(root, witness)?;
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

/// Append spans to consecutive destination pins. Source pins and private
/// bytes may start at any bit offset, independently of the destination.
struct Destination<'w> {
    words: &'w mut [u64],
    base: usize,
    pin: u32,
}

impl<'w> Destination<'w> {
    fn new(words: &'w mut [u64], base: usize, pin: u32) -> Self {
        Self { words, base, pin }
    }

    #[inline]
    fn put(&mut self, value: u64, bits: u32) {
        write_chunk(self.words, self.base, self.pin, bits, value);
        self.pin += bits;
    }

    fn digits(&mut self, width: u32, mut digits: impl Iterator<Item = u64>) {
        for i in (0..width).step_by(64) {
            self.put(digits.next().unwrap_or(0), (width - i).min(64));
        }
    }

    fn pins(&mut self, base: usize, pin: u32, mut len: u32) {
        // Preserve forward copy order for a select within the same frame.
        let mut bit = pin - 1;
        while len > 0 {
            let n = len.min(64 - bit % 64).min(64 - (self.pin - 1) % 64);
            self.put(self.words[base + bit as usize / 64] >> (bit % 64), n);
            bit += n;
            len -= n;
        }
    }

    fn private(&mut self, bytes: &[u8], mut at: usize, mut len: usize) {
        while len > 0 {
            let tail = &bytes[at / 8..];
            let (n, value) = if at.is_multiple_of(8) && len >= 64 {
                (64, u64::from_le_bytes(tail[..8].try_into().unwrap()))
            } else {
                (len.min(8 - at % 8), u64::from(tail[0] >> (at % 8)))
            };
            self.put(value, n as u32);
            at += n;
            len -= n;
        }
    }

    fn bus(&mut self, base: usize, unit: u64, bus: &Bus, mut at: usize, len: usize) {
        let end = at + len;
        while at < end {
            let n = (64 - at % 64).min(end - at);
            let value = bus.word(at / 64, self.words, base, unit);
            self.put(value >> (at % 64), n as u32);
            at += n;
        }
    }

    /// A conditional assignment reads every source pin before changing any
    /// destination pin. Snapshot only when the two ranges might overlap.
    fn assign(&mut self, unit: u64, bus: &Bus) {
        if apart(bus, self.pin, bus.len()) {
            self.bus(self.base, unit, bus, 0, bus.len());
        } else {
            let words: super::limbs::Digits = bus.words(self.words, self.base, unit).collect();
            self.digits(bus.len() as u32, words.into_iter());
        }
    }

    fn output(&mut self, frame: Frame<'_>, unit: u64, start: u32, len: u32) {
        if let Some(pin) = frame.chip.output_span(start as usize, len as usize) {
            self.pins(frame.base, pin, len);
        } else {
            self.bus(
                frame.base,
                unit,
                &frame.chip.program.output,
                start as usize,
                len as usize,
            );
        }
    }
}

impl<'a> FrameWriter<'a> {
    fn call(
        &mut self,
        caller: Frame<'a>,
        i: usize,
        witness: &mut [u64],
        slots: &mut [Option<&'a [u8]>],
    ) -> Result<(), String> {
        let program = &caller.chip.program;
        let site = &program.calls[i];
        let child = |j: usize| caller.node.child_nodes[j] as usize;
        let callee = self.frame(child(i));
        if callee.node.chip_idx != site.callee_idx as usize {
            return Err("call site and child frame disagree on the callee".into());
        }
        let mut dst = Destination::new(witness, callee.base, 1);
        for span in &site.arg_spans {
            match *span {
                ArgSpan::Fill { one, len } => {
                    // Frame inputs start zeroed.
                    if one && self.unit != 0 {
                        dst.digits(len, std::iter::repeat(u64::MAX));
                    } else {
                        dst.pin += len;
                    }
                }
                ArgSpan::Pins { start_pin, len } => dst.pins(caller.base, start_pin, len),
                ArgSpan::Priv {
                    slot,
                    start_bit,
                    len,
                } => {
                    let i = slot as usize;
                    let bytes = match slots[i] {
                        Some(bytes) => bytes,
                        None => *slots[i].insert(self.take(program.priv_slot_bits[i] / 8)?),
                    };
                    dst.private(bytes, start_bit as usize, len as usize);
                }
                ArgSpan::ChildOut {
                    call_idx,
                    start_bit,
                    len,
                } => {
                    let previous = self.frame(child(call_idx as usize));
                    dst.output(previous, self.unit, start_bit, len);
                }
                ArgSpan::Bus(ref bus) => dst.bus(caller.base, self.unit, bus, 0, bus.len()),
            }
        }
        debug_assert_eq!((dst.pin - 1) as usize, callee.chip.program.input_bits);

        if !self.deferred.defer_call(caller, i, callee, witness) {
            self.exec_node(callee, witness)?;
        } else if callee.chip.program.output_start_pin.is_none() {
            // Deferral already wrote the result directly to the return pins.
            return Ok(());
        }
        if site.ret_pin > 0 && site.ret_bits > 0 {
            Destination::new(witness, caller.base, site.ret_pin).output(
                callee,
                self.unit,
                0,
                site.ret_bits,
            );
        }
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
    super::limbs::from_words(bus.words(witness, base, unit))
}

fn write_integer(witness: &mut [u64], base: usize, pin: u32, width: u32, x: &num_bigint::BigUint) {
    Destination::new(witness, base, pin).digits(width, x.iter_u64_digits());
}

/// Whether `bus` reads none of the `len` pins from `out`. It may then be read a word at a
/// time while those pins are written: none of its bits waits for an earlier one.
#[inline]
fn apart(bus: &Bus, out: u32, len: usize) -> bool {
    bus.pins()
        .is_none_or(|(low, high)| high < out || low as usize >= out as usize + len)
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
    let words = bus.words(witness, base, unit);
    let used = limbs.get_mut(..words.len())?;
    for (limb, word) in used.iter_mut().zip(words) {
        *limb = word;
    }
    Some(limbs)
}

/// Writes the low `width` bits of the integer `limbs` from pin `pin`. Past its limbs the
/// integer is zero.
#[inline]
fn write_limbs(witness: &mut [u64], base: usize, pin: u32, width: u32, limbs: &[u64]) {
    Destination::new(witness, base, pin).digits(width, limbs.iter().copied());
}

#[cfg(test)]
mod tests;
