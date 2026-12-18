//! Decode the witness instructions and call sites of one IWK1 frame.
//! Resolve affine lookups while the original B matrix is still available.

use super::{FrameProgram, Matrix, Reader};
use crate::r1cs::circuit::{AddChunk, ArgSpan, Bus, CallSite, Division, MuxBits, Numerator, Step};

#[cfg(test)]
mod tests;

/// Build a bus in its final flat storage, including for adjacent product
/// operands and call arguments whose widths are unknown until the next tag.
#[derive(Default)]
struct Forms {
    ends: Vec<u32>,
    pins: Vec<u32>,
}

impl Forms {
    fn push(&mut self, form: &[u32]) -> Result<(), String> {
        self.pins.extend_from_slice(form);
        self.ends
            .push(u32::try_from(self.pins.len()).map_err(|_| "bus exceeds 32-bit pin offsets")?);
        Ok(())
    }

    fn take(&mut self) -> Bus {
        let Self { ends, pins } = std::mem::take(self);
        Bus::from_parts(ends, pins)
    }
}

impl Reader<'_> {
    pub(super) fn program(
        &mut self,
        b: &Matrix,
        input_bits: usize,
        local_bits: usize,
        priv_slots: usize,
    ) -> Result<FrameProgram, String> {
        let output = self.bus()?;
        let output_start_pin = output.contiguous();
        let output_pins = output.leading_pins();

        let num_calls = self.u32()? as usize;
        let mut calls = Vec::with_capacity(num_calls);
        let mut priv_slot_bits = vec![0usize; priv_slots];
        for _ in 0..num_calls {
            let callee_idx = self.u32()?;
            let ret_pin = self.u32()?;
            let ret_bits = self.u32()?;
            let arg_spans = self.arg_spans(&mut priv_slot_bits)?;
            let expected = self.bus()?;
            calls.push(CallSite {
                callee_idx,
                ret_pin,
                ret_bits,
                arg_spans,
                expected,
            });
        }
        let mut steps = self.def_steps()?;
        for step in &mut steps {
            if let Step::Affine { out_pin, vals } = step
                && let Some(first) = b.lookup(*out_pin, vals)
            {
                *step = Step::AffineLookup {
                    out_pin: *out_pin,
                    first,
                    bits: vals.len(),
                };
            }
        }
        Ok(FrameProgram {
            steps,
            input_bits,
            local_bits,
            priv_slots,
            priv_slot_bits,
            output_start_pin,
            output_pins,
            output,
            calls,
        })
    }

    fn nonzero_modulus(&mut self) -> Result<num_bigint::BigUint, String> {
        let value = num_bigint::BigUint::new(self.u32_vec()?);
        if value.bits() == 0 {
            return Err("zero modulus in arithmetic witness step".into());
        }
        Ok(value)
    }

    fn bus(&mut self) -> Result<Bus, String> {
        let len = self.vector_len()?;
        self.bus_of_len(len)
    }

    fn bus_of_len(&mut self, len: usize) -> Result<Bus, String> {
        let mut forms = Forms::default();
        forms.ends.reserve(len);
        for _ in 0..len {
            forms.push(&self.short_form()?)?;
        }
        Ok(forms.take())
    }

    /// Gather adjacent XOR forms into one bus. All other spans stay whole,
    /// including long fills and spans of consecutive pins.
    fn arg_spans(&mut self, priv_slot_bits: &mut [usize]) -> Result<Vec<ArgSpan>, String> {
        let mut spans = Vec::new();
        let mut forms = Forms::default();
        let flush = |forms: &mut Forms, spans: &mut Vec<ArgSpan>| {
            if !forms.ends.is_empty() {
                spans.push(ArgSpan::Bus(Box::new(forms.take())));
            }
        };
        for _ in 0..self.u32()? {
            let tag = self.u8()?;
            if tag == 5 {
                forms.push(&self.short_form()?)?;
                continue;
            }
            flush(&mut forms, &mut spans);
            spans.push(match tag {
                0 | 1 => ArgSpan::Fill {
                    one: tag == 1,
                    len: self.u32()?,
                },
                2 => ArgSpan::Pins {
                    start_pin: self.u32()?,
                    len: self.u32()?,
                },
                3 => {
                    let (slot, start_bit, len) = (self.u32()?, self.u32()?, self.u32()?);
                    let width = priv_slot_bits
                        .get_mut(slot as usize)
                        .ok_or("invalid private slot")?;
                    *width = (*width).max(start_bit as usize + len as usize);
                    ArgSpan::Priv {
                        slot,
                        start_bit,
                        len,
                    }
                }
                4 => ArgSpan::ChildOut {
                    call_idx: self.u32()?,
                    start_bit: self.u32()?,
                    len: self.u32()?,
                },
                _ => return Err(format!("unknown ArgSpan tag {tag}")),
            });
        }
        flush(&mut forms, &mut spans);
        Ok(spans)
    }

    // Most XOR forms fit inline until appended to a bus or a select run.
    fn short_form(&mut self) -> Result<smallvec::SmallVec<[u32; 4]>, String> {
        let n = self.vector_len()?;
        let mut pins = smallvec::SmallVec::with_capacity(n);
        self.extend_u32s(n, &mut pins)?;
        Ok(pins)
    }

    fn mux(&mut self, steps: &mut Vec<Step>) -> Result<(), String> {
        let out_pin = self.u32()?;
        let dir = self.short_form()?;
        let width = self.vector_len()?;
        if width == 1 {
            let x = self.short_form()?;
            if self.vector_len()? != 1 {
                return Err("mismatched mux widths".into());
            }
            let y = self.short_form()?;
            if let Some(Step::MuxBits {
                out_pin: first,
                bits,
            }) = steps.last_mut()
                && first.checked_add(bits.count) == Some(out_pin)
            {
                bits.push(&dir, &x, &y);
            } else {
                let mut bits = MuxBits::default();
                bits.push(&dir, &x, &y);
                steps.push(Step::MuxBits { out_pin, bits });
            }
        } else {
            let x = self.bus_of_len(width)?;
            let y = self.bus()?;
            if x.len() != y.len() {
                return Err("mismatched mux widths".into());
            }
            steps.push(Step::Mux {
                out_pin,
                dir: dir.into_vec(),
                x,
                y,
            });
        }
        Ok(())
    }

    fn steps(&mut self, count: usize) -> Result<Vec<Step>, String> {
        let mut steps = Vec::with_capacity(count.min(256));
        let mut products: [Forms; 2] = Default::default();
        let mut first = 0u32;
        let flush = |steps: &mut Vec<Step>, out_pin, [a, b]: &mut [Forms; 2]| {
            if !a.ends.is_empty() {
                steps.push(Step::Products {
                    out_pin,
                    a: a.take(),
                    b: b.take(),
                });
            }
        };
        for _ in 0..count {
            let tag = self.u8()?;
            if tag == 1 {
                let out = self.u32()?;
                let (a, b) = (self.short_form()?, self.short_form()?);
                // A gap or an input that could read an earlier output starts
                // a new group. The first product can read any pin.
                if first.checked_add(products[0].ends.len() as u32) != Some(out)
                    || a.iter().chain(&b).any(|&pin| pin >= first)
                {
                    flush(&mut steps, first, &mut products);
                }
                if products[0].ends.is_empty() {
                    first = out;
                }
                products[0].push(&a)?;
                products[1].push(&b)?;
            } else {
                flush(&mut steps, first, &mut products);
                if tag == 2 {
                    self.mux(&mut steps)?;
                } else {
                    steps.push(self.step(tag)?);
                }
            }
        }
        flush(&mut steps, first, &mut products);
        for step in &mut steps {
            if let Step::MuxBits { bits, .. } = step {
                bits.data.shrink_to_fit();
            }
        }
        steps.shrink_to_fit();
        Ok(steps)
    }
    /// A definition's counted steps, with its late sections balanced.
    fn def_steps(&mut self) -> Result<Vec<Step>, String> {
        let num_steps = self.u32()? as usize;
        let steps = self.steps(num_steps)?;
        let mut open = false;
        for step in &steps {
            let begin = matches!(step, Step::LateBegin);
            if (begin && open) || (matches!(step, Step::LateEnd) && !open) {
                return Err("unbalanced late steps".into());
            }
            open = (open || begin) && !matches!(step, Step::LateEnd);
        }
        if open {
            return Err("unbalanced late steps".into());
        }
        Ok(steps)
    }
    fn step(&mut self, tag: u8) -> Result<Step, String> {
        match tag {
            0 => {
                let out_pin = self.u32()?;
                let bits = self.u32()?;
                let tag = self.u8()?;
                if tag != 0 {
                    return Err(format!("unsupported IWK1 private input tag {tag}"));
                }
                Ok(Step::Priv { out_pin, bits })
            }
            3 => Ok(Step::Affine {
                out_pin: self.u32()?,
                vals: self.bus()?,
            }),
            4 => {
                let out_pin = self.u32()?;
                let x = self.bus()?;
                let y = self.bus()?;
                let mask = self.bus()?;
                if mask.is_empty()
                    && let Some(chunks) = AddChunk::plan(&x, &y, out_pin)
                {
                    return Ok(Step::PackedAdd { out_pin, chunks });
                }
                Ok(Step::AddMasked {
                    out_pin,
                    x,
                    y,
                    mask,
                })
            }
            5 => Ok(Step::SubExact {
                out_pin: self.u32()?,
                x: self.bus()?,
                y: self.bus()?,
            }),
            8 => Ok(Step::WriteIf {
                dst_pin: self.u32()?,
                guard: self.u32_vec()?,
                vals: self.bus()?,
            }),
            18 => Ok(Step::LateBegin),
            19 => Ok(Step::LateEnd),
            tag @ (10 | 12 | 17 | 20) => {
                let (quot_pin, rem_pin, width) = (self.u32()?, self.u32()?, self.u32()?);
                let modulus = self.nonzero_modulus()?;
                let numerator = match tag {
                    10 => Numerator::Value(self.bus()?),
                    12 => Numerator::Product(self.bus()?, self.bus()?),
                    _ => {
                        let product = if tag == 20 {
                            Some((self.bus()?, self.bus()?))
                        } else {
                            None
                        };
                        let mut terms = Vec::new();
                        for _ in 0..self.u32()? {
                            terms.push((num_bigint::BigUint::new(self.u32_vec()?), self.bus()?));
                        }
                        if quot_pin == 0 || rem_pin == 0 || (terms.is_empty() && product.is_none())
                        {
                            return Err("invalid linear quotient hint".into());
                        }
                        Numerator::Linear { terms, product }
                    }
                };
                Ok(Step::DivRem(Box::new(Division {
                    quot_pin,
                    rem_pin,
                    width,
                    modulus,
                    numerator,
                })))
            }
            13 => {
                let (out_pin, in_pin, in_bits, k) =
                    (self.u32()?, self.u32()?, self.u32()?, self.u32()?);
                if !(1..=63).contains(&k) || in_pin == 0 || out_pin == 0 {
                    return Err("invalid Mersenne fold hint".into());
                }
                Ok(Step::MersenneFold {
                    out_pin,
                    in_pin,
                    in_bits,
                    k,
                })
            }
            11 => Ok(Step::FieldQuotient {
                out_pin: self.u32()?,
                width: self.u32()?,
                modulus: self.nonzero_modulus()?,
                x: self.bus()?,
                y: self.bus()?,
            }),
            14 => Ok(Step::BabaiSplit {
                out_pin: self.u32()?,
                half_digits: self.u32()?,
                modulus: self.nonzero_modulus()?,
                basis: [
                    self.nonzero_modulus()?,
                    self.nonzero_modulus()?,
                    self.nonzero_modulus()?,
                ],
                k: self.bus()?,
            }),
            15 => {
                let (out_pin, digits) = (self.u32()?, self.u32()?);
                let modulus = self.nonzero_modulus()?;
                let basis = [self.nonzero_modulus()?, self.nonzero_modulus()?];
                let [a, b] = &basis;
                if a * a + a * b + b * b != modulus {
                    return Err("scalar split basis does not have the modulus as its norm".into());
                }
                Ok(Step::ScalarSplit {
                    out_pin,
                    digits,
                    basis,
                    k: self.bus()?,
                })
            }
            16 => {
                let (out_pin, width) = (self.u32()?, self.u32()?);
                let modulus = self.nonzero_modulus()?;
                let (k, p) = (self.bus()?, self.bus()?);
                if p.len() != 2 * width as usize {
                    return Err("point hint needs two coordinates".into());
                }
                Ok(Step::PointMul {
                    out_pin,
                    width,
                    modulus,
                    k,
                    p,
                })
            }
            9 => Ok(Step::Call {
                site_idx: self.u32()?,
            }),
            tag => Err(format!("unknown Step tag {tag}")),
        }
    }
}
