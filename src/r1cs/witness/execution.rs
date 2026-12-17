//! Walk the frame call graph. A call first binds its inputs, then writes
//! the callee output, and finally transfers that output to the caller.

use super::{
    FrameWriter, apart, copy_bit_span, copy_bus, copy_output, copy_priv_span,
    deferred::defer_call,
    eval_form, fill_blake3_compress_words, fill_blake3_compress_xof_words, get_pin,
    hints::{eisenstein_split, point_mul},
    read_integer, read_limbs, set_pin, write_bus, write_chunk, write_difference, write_integer,
    write_limbs, write_products, write_sum,
};
use crate::r1cs::{bus::read_chunk, circuit::Step, limbs};

impl FrameWriter<'_> {
    pub(super) fn exec_node(
        &mut self,
        node_idx: usize,
        witness: &mut [u64],
        w_base: usize,
    ) -> Result<(), String> {
        let circuit = self.circuit;
        let node = circuit.nodes.frame(node_idx);
        let chip = &circuit.defs[node.chip_idx];
        let unit = self.unit;

        if chip.is_blake3 {
            fill_blake3_compress_words(&mut witness[w_base..w_base + 186]);
            return Ok(());
        }
        if chip.name == "blake3Merkle" && chip.program.input_bits == 897 && chip.used_words == 191 {
            super::blake3::fill_merkle(&mut witness[w_base..w_base + 191]);
            return Ok(());
        }
        if chip.is_blake3_xof {
            fill_blake3_compress_xof_words(&mut witness[w_base..w_base + 190]);
            return Ok(());
        }
        if let Some(blake2) = chip.blake2 {
            blake2.fill(&mut witness[w_base..w_base + blake2.words()], unit != 0);
            return Ok(());
        }

        let mut priv_slots: Vec<Option<&[u8]>> = vec![None; chip.program.priv_slots];
        let mut st_idx = 0usize;

        while st_idx < chip.program.steps.len() {
            match &chip.program.steps[st_idx] {
                Step::LateBegin => {
                    if let Some(end) = self.deferred.late_end(node.chip_idx, w_base, st_idx + 1) {
                        st_idx = end;
                    }
                }
                Step::LateEnd => {}
                Step::Priv { out_pin, bits } => {
                    let bits = *bits as usize;
                    let bytes = self.take(bits.div_ceil(8))?;
                    if bits % 8 != 0 && (bytes[bits / 8] >> (bits % 8)) != 0 {
                        return Err("nonzero padding in private bit string".into());
                    }
                    copy_priv_span(witness, bytes, 0, w_base, (*out_pin - 1) as usize, bits);
                }
                Step::Product { out_pin, a, b } => {
                    let val =
                        eval_form(unit, witness, w_base, a) && eval_form(unit, witness, w_base, b);
                    set_pin(witness, w_base, *out_pin, val);
                }
                Step::MuxBits { out_pin, bits } => {
                    bits.run(
                        witness,
                        |w, p| u64::from(get_pin(unit, w, w_base, p)),
                        |w, i, x| set_pin(w, w_base, *out_pin + i, x != 0),
                    );
                }
                Step::Mux { out_pin, dir, x, y } => {
                    let d = eval_form(unit, witness, w_base, dir);
                    let chosen = if d { y } else { x };
                    if let Some(p0) = chosen.contiguous() {
                        copy_bit_span(
                            witness,
                            w_base,
                            (p0 - 1) as usize,
                            w_base,
                            (*out_pin - 1) as usize,
                            chosen.len(),
                        );
                    } else {
                        write_bus(witness, unit, w_base, *out_pin, chosen, true);
                    }
                }
                Step::AffineLookup {
                    out_pin,
                    first,
                    bits,
                } => {
                    let mut at = *first;
                    let end = first + bits;
                    while at < end {
                        let pin = out_pin + (at - first) as u32;
                        let n = (end - at).min(64 - at % 64);
                        let packet =
                            chip.local_b
                                .forward()
                                .lookup_packet(at / 64, &witness[w_base..], unit);
                        // B encodes form XOR output. Cancel the current output,
                        // even if this frame already contains witness values.
                        let value =
                            (packet >> (at % 64)) ^ read_chunk(witness, w_base, pin, n as u32);
                        write_chunk(witness, w_base, pin, n as u32, value);
                        at += n;
                    }
                }
                Step::Affine { out_pin, vals } => {
                    write_bus(witness, unit, w_base, *out_pin, vals, true);
                }
                Step::Products { out_pin, a, b } => {
                    write_products(witness, unit, w_base, *out_pin, a, b, true);
                }
                Step::ProductRun {
                    out_pin,
                    x_pin,
                    bit_pin,
                    bits,
                } => {
                    let value = if get_pin(unit, witness, w_base, *bit_pin) {
                        read_chunk(witness, w_base, *x_pin, *bits)
                    } else {
                        0
                    };
                    write_chunk(witness, w_base, *out_pin, *bits, value);
                }
                Step::WordAdd {
                    out_pin,
                    bits,
                    x,
                    y,
                } => {
                    let load = |src: &crate::r1cs::circuit::AddWord| {
                        let [a, b] = src.parts;
                        let low = read_chunk(witness, w_base, a.pin, u32::from(a.bits)) << a.shift;
                        let high = read_chunk(witness, w_base, b.pin, u32::from(b.bits)) << b.shift;
                        (low | high) ^ (src.unit & 0u64.wrapping_sub(unit))
                    };
                    let sum = load(x).wrapping_add(load(y));
                    write_chunk(witness, w_base, *out_pin, *bits, sum);
                }
                Step::PackedAdd { out_pin, chunks } => {
                    let unit = 0u64.wrapping_sub(unit);
                    let mut carry = 0u128;
                    let mut pin = *out_pin;
                    for c in chunks {
                        let x = read_chunk(witness, w_base, c.x_pin, c.bits) ^ (c.x_mask & unit);
                        let y = read_chunk(witness, w_base, c.y_pin, c.bits) ^ (c.y_mask & unit);
                        let sum = u128::from(x) + u128::from(y) + carry;
                        write_chunk(witness, w_base, pin, c.bits, sum as u64);
                        carry = sum >> c.bits;
                        pin += c.bits;
                    }
                }
                Step::AddMasked {
                    out_pin,
                    x,
                    y,
                    mask,
                } => {
                    write_sum(witness, unit, w_base, *out_pin, x, y, mask, true);
                }
                Step::DivRemConst {
                    quot_pin,
                    rem_pin,
                    width,
                    modulus,
                    x,
                } => {
                    if let Some(n) = read_limbs::<8>(unit, witness, w_base, x)
                        && let Some(d) = limbs::limbs::<4>(modulus)
                    {
                        let (q, r) = limbs::div_rem(&n, &d);
                        write_limbs(witness, w_base, *quot_pin, *width, &q);
                        if *rem_pin != 0 {
                            write_limbs(witness, w_base, *rem_pin, *width, &r);
                        }
                    } else {
                        let n = read_integer(unit, witness, w_base, x);
                        let q = &n / modulus;
                        write_integer(witness, w_base, *quot_pin, *width, &q);
                        if *rem_pin != 0 {
                            let r = n - &q * modulus;
                            write_integer(witness, w_base, *rem_pin, *width, &r);
                        }
                    }
                }
                Step::ProductDivRem {
                    quot_pin,
                    rem_pin,
                    width,
                    modulus,
                    x,
                    y,
                } => {
                    if let Some(a) = read_limbs::<4>(unit, witness, w_base, x)
                        && let Some(b) = read_limbs::<4>(unit, witness, w_base, y)
                        && let Some(d) = limbs::limbs::<4>(modulus)
                    {
                        let (q, r) = limbs::div_rem(&limbs::mul(&a, &b), &d);
                        write_limbs(witness, w_base, *quot_pin, *width, &q);
                        write_limbs(witness, w_base, *rem_pin, *width, &r);
                    } else {
                        let product = read_integer(unit, witness, w_base, x)
                            * read_integer(unit, witness, w_base, y);
                        let q = &product / modulus;
                        let r = product - &q * modulus;
                        write_integer(witness, w_base, *quot_pin, *width, &q);
                        write_integer(witness, w_base, *rem_pin, *width, &r);
                    }
                }
                Step::LinearDivRem {
                    quot_pin,
                    rem_pin,
                    width,
                    modulus,
                    coeffs,
                    xs,
                    product,
                } => {
                    let mut sum: num_bigint::BigUint = coeffs
                        .iter()
                        .zip(xs)
                        .map(|(c, x)| c * read_integer(unit, witness, w_base, x))
                        .sum();
                    if let Some((a, b)) = product {
                        sum += read_integer(unit, witness, w_base, a)
                            * read_integer(unit, witness, w_base, b);
                    }
                    let q = &sum / modulus;
                    let r = sum - &q * modulus;
                    if q.bits() > u64::from(*width) {
                        return Err(format!(
                            "linear quotient out of range in chip {}",
                            chip.name
                        ));
                    }
                    write_integer(witness, w_base, *quot_pin, *width, &q);
                    write_integer(witness, w_base, *rem_pin, modulus.bits() as u32, &r);
                }
                Step::MersenneFold {
                    out_pin,
                    in_pin,
                    in_bits,
                    k,
                } => {
                    let mask = (1u64 << k) - 1;
                    let mut sum = 0;
                    for i in (0..*in_bits).step_by(*k as usize) {
                        sum += read_chunk(witness, w_base, in_pin + i, (*k).min(in_bits - i));
                        sum = (sum & mask) + (sum >> k);
                    }
                    write_chunk(witness, w_base, *out_pin, *k, sum);
                }
                Step::FieldQuotient {
                    out_pin,
                    width,
                    modulus,
                    x,
                    y,
                } => {
                    // An odd modulus of up to 256 bits, as a field's is, takes the limb path.
                    if let Some(n) = read_limbs::<4>(unit, witness, w_base, x)
                        && let Some(d) = read_limbs::<4>(unit, witness, w_base, y)
                        && let Some(m) = limbs::limbs::<4>(modulus)
                        && m[0] & 1 == 1
                        && m != [1, 0, 0, 0]
                    {
                        let slope = limbs::quotient(&n, &d, &m);
                        write_limbs(witness, w_base, *out_pin, *width, &slope);
                    } else {
                        let n = read_integer(unit, witness, w_base, x);
                        let d = read_integer(unit, witness, w_base, y);
                        let slope = d
                            .modinv(modulus)
                            .map(|inv| (n * inv) % modulus)
                            .unwrap_or_default();
                        write_integer(witness, w_base, *out_pin, *width, &slope);
                    }
                }
                Step::BabaiSplit {
                    out_pin,
                    half_digits,
                    modulus,
                    basis: [a, b, c],
                    k,
                } => {
                    let k = read_integer(unit, witness, w_base, k);
                    let scale = 2 * modulus.bits() + 64;
                    let c1 = (&k * ((c << scale) / modulus)) >> scale;
                    let c2 = (&k * ((b << scale) / modulus)) >> scale;
                    let bits = 2 * *half_digits;
                    let offset = (num_bigint::BigUint::from(1u8) << bits) - 1u8;
                    let low = &c1 * a + &c2 * b;
                    let high = &c2 * c;
                    let split = [(&offset + &k, low), (&offset + &c1 * b, high)];
                    for (i, (plus, minus)) in split.into_iter().enumerate() {
                        if plus < minus
                            || (&plus - &minus) >> (bits + 1) != num_bigint::BigUint::ZERO
                        {
                            return Err(format!("scalar split out of range in chip {}", chip.name));
                        }
                        let f = plus - minus;
                        let pin = *out_pin + i as u32 * (bits + 1);
                        write_integer(witness, w_base, pin, bits, &((&f + 1u8) >> 1));
                        set_pin(witness, w_base, pin + bits, f.bit(0));
                    }
                }
                Step::ScalarSplit {
                    out_pin,
                    digits,
                    basis: [a, b],
                    k,
                } => {
                    let k = read_integer(unit, witness, w_base, k);
                    let offset = num_bigint::BigInt::from(1u8) << *digits;
                    for (i, w) in eisenstein_split(a, b, &k).into_iter().enumerate() {
                        // w = 2E - (2^digits - 1) - e, so w + 2^digits = 2E + (1 - e).
                        let f = w + &offset;
                        let Some(f) = f
                            .to_biguint()
                            .filter(|f| f.bits() <= u64::from(*digits) + 1)
                        else {
                            return Err(format!("scalar split out of range in chip {}", chip.name));
                        };
                        let pin = *out_pin + i as u32 * (*digits + 1);
                        write_integer(witness, w_base, pin, *digits, &(&f >> 1));
                        set_pin(witness, w_base, pin + *digits, !f.bit(0));
                    }
                }
                Step::PointMul {
                    out_pin,
                    width,
                    modulus,
                    k,
                    p,
                } => {
                    let k = read_integer(unit, witness, w_base, k);
                    let coordinates = read_integer(unit, witness, w_base, p);
                    let y = &coordinates >> *width;
                    let x = coordinates - (&y << *width);
                    let (x, y) = point_mul(modulus, &k, &x, &y);
                    write_integer(witness, w_base, *out_pin, *width, &x);
                    write_integer(witness, w_base, *out_pin + *width, *width, &y);
                }
                Step::SubExact { out_pin, x, y } => {
                    let borrow = write_difference(witness, unit, w_base, *out_pin, x, y, true);
                    debug_assert!(!borrow, "SubExact underflow in chip {}", chip.name);
                }
                Step::WriteIf {
                    dst_pin,
                    guard,
                    vals,
                } => {
                    let write = eval_form(unit, witness, w_base, guard);
                    if write && apart(vals, *dst_pin, vals.len()) {
                        let (len, dst) = (vals.len(), (*dst_pin - 1) as usize);
                        copy_bus(witness, unit, vals, w_base, 0, len, w_base, dst);
                    } else if write {
                        let evaluated: Vec<bool> = vals
                            .iter()
                            .map(|f| eval_form(unit, witness, w_base, &f))
                            .collect();
                        for (i, v) in evaluated.into_iter().enumerate() {
                            set_pin(witness, w_base, *dst_pin + i as u32, v);
                        }
                    }
                }
                Step::Call { site_idx } => {
                    let s_idx = *site_idx as usize;
                    let site = &chip.program.calls[s_idx];
                    let child_node_idx = node.child_nodes[s_idx] as usize;
                    let callee_base = self.frame(child_node_idx);
                    self.bind_inputs(
                        node_idx,
                        w_base,
                        s_idx,
                        witness,
                        &mut priv_slots,
                        callee_base,
                    )?;
                    let ahead = defer_call(
                        circuit,
                        chip,
                        s_idx,
                        w_base,
                        callee_base,
                        witness,
                        &mut self.deferred,
                    );
                    if !ahead {
                        self.exec_node(child_node_idx, witness, callee_base)?;
                    }
                    let callee = &circuit.defs[site.callee_idx as usize];
                    // A deferred callee without contiguous output pins had its output written
                    // straight to the return pins.
                    let returned = ahead && callee.program.output_start_pin.is_none();

                    if site.ret_pin > 0 && site.ret_bits > 0 && !returned {
                        copy_output(
                            witness,
                            unit,
                            callee,
                            callee_base,
                            0,
                            site.ret_bits as usize,
                            w_base,
                            (site.ret_pin - 1) as usize,
                        );
                    }
                }
            }
            st_idx += 1;
        }

        Ok(())
    }
}
