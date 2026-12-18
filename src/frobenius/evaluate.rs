//! Contract switched coefficients directly into the verifier's terminal functional.
//! A local lane vector d reused at scales a contributes
//!     `weight(m) * sum_j tau[j] * L_rho(a * d[j])`.
//! Summation commutes with the binary-linear switch. For a short run we use
//! the one shared L_rho table. A frequently reused profile warrants compiling
//! the entire map from a to the packed coefficient.
use super::{algebra::EncodedOmega, *};
use crate::{
    field::{PrecompR, build_byte_table},
    r1cs::CopyColumn,
};
use std::sync::OnceLock;

/// Sum the weights selected by each of the 128 bits of the input words.
/// Repeated frame invocations and trace-dual lane profiles use the same
/// operation. Four bits per bucket group keep the scratch at 8 KiB.
fn columns(n: usize, pair: impl Fn(usize) -> (F128, F128)) -> [F128; 128] {
    let mut buckets = [[F128::ZERO; 16]; 32];
    let mut i = 0;
    while i < n {
        let (word, weight) = pair(i);
        if word != F128::ZERO && weight != F128::ZERO {
            let bits = (word.lo() as u128) | ((word.hi() as u128) << 64);
            let mut c = 0;
            while c < 32 {
                let digit = ((bits >> (4 * c)) & 15) as usize;
                buckets[c][digit] = buckets[c][digit].xor(weight);
                c += 1;
            }
        }
        i += 1;
    }
    let mut out = [F128::ZERO; 128];
    let mut c = 0;
    while c < 32 {
        let b = &mut buckets[c];
        out[4 * c + 3] = fold_digit(b, 8);
        out[4 * c + 2] = fold_digit(b, 4);
        out[4 * c + 1] = fold_digit(b, 2);
        out[4 * c] = b[1];
        c += 1;
    }
    out
}

/// The upper half sums to the column for this bit. Merge it into
/// the lower half before considering the remaining bits.
#[inline(always)]
fn fold_digit(b: &mut [F128; 16], half: usize) -> F128 {
    let mut total = F128::ZERO;
    let mut j = 0;
    while j < half {
        let high = b[half + j];
        total = total.xor(high);
        b[j] = b[j].xor(high);
        j += 1;
    }
    total
}

/// A profile can span a flat frame or a sequence of relocated copy
/// batches. Fold in source order without flattening the batches.
trait Pairs {
    fn fold(self, init: UnredAcc, step: impl Fn(UnredAcc, F128, F128) -> UnredAcc) -> UnredAcc;
}

struct Indexed<F>(usize, F);

impl<F: Fn(usize) -> (F128, F128)> Pairs for Indexed<F> {
    #[inline]
    fn fold(self, mut sum: UnredAcc, step: impl Fn(UnredAcc, F128, F128) -> UnredAcc) -> UnredAcc {
        let mut i = 0;
        while i < self.0 {
            let (a, w) = self.1(i);
            sum = step(sum, a, w);
            i += 1;
        }
        sum
    }
}

struct CopyRun<'a, W>(crate::r1cs::ColumnUses<'a>, &'a [F128], W);

impl<W: Fn(usize) -> F128> Pairs for CopyRun<'_, W> {
    #[inline]
    fn fold(self, init: UnredAcc, step: impl Fn(UnredAcc, F128, F128) -> UnredAcc) -> UnredAcc {
        self.0
            .fold(init, |sum, p, m| step(sum, self.1[p], self.2(m)))
    }
}

struct Switch {
    tau: [F128; 128],
    common: Box<[[F128; 256]; 16]>,
    encoded: EncodedOmega,
}

impl Switch {
    fn new(rho: &[F128; 7]) -> Self {
        Self::prepare(FrobTables::global(), rho)
    }

    fn prepare(ft: &FrobTables, rho: &[F128; 7]) -> Self {
        let basis = switch_basis(ft, rho);
        Self {
            tau: ft.tau,
            common: build_byte_table(&basis),
            encoded: encode_omega(&basis),
        }
    }

    fn table(&self, n: usize, pair: impl Fn(usize) -> (F128, F128)) -> Box<[[F128; 256]; 16]> {
        let image = tower_poly_mul_adj(&columns(n, pair), &self.encoded);
        build_byte_table(&image)
    }

    fn lane_table(&self, start: usize, lanes: &[F128]) -> Box<[[F128; 256]; 16]> {
        self.table(lanes.len(), |j| (lanes[j], self.tau[start + j]))
    }

    fn invocation_table(
        &self,
        first: usize,
        alpha: &[F128],
        h: &[F128],
        high: &[F128],
    ) -> Box<[[F128; 256]; 16]> {
        self.table(alpha.len(), |i| {
            let addr = first + i;
            (alpha[i], h[addr / high.len()].mul(high[addr % high.len()]))
        })
    }

    /// Pack the switched lanes with the trace-dual basis.
    #[inline]
    fn coefficient(&self, start: usize, lanes: &[F128], image: impl Fn(F128) -> F128) -> F128 {
        let mut coeff = UnredAcc::default();
        let mut j = 0;
        while j < lanes.len() {
            let d = lanes[j];
            if d != F128::ZERO {
                coeff.mac(self.tau[start + j], image(d));
            }
            j += 1;
        }
        coeff.reduce()
    }

    /// Combine the frame invocations once for all local words.
    ///
    /// Split each address at the stride boundary. Its terminal weight is
    /// w[i] * low[offset + p], where w[i] includes h and the high EQ
    /// factor for invocation i. By binary linearity, we can tabulate
    /// x -> sum_i w[i] L_rho(alpha[i] * x) and apply it to each local
    /// lane before multiplying by the low factor for word p.
    fn repeated_frame(
        &self,
        tiles: &[Tile],
        base: usize,
        alpha: &[F128],
        h: &[F128],
        axes: &EqAxes,
    ) -> F128 {
        let EqAxes { low, high } = axes;
        let stride = low.len();
        let first = base / stride;
        let offset = base % stride;
        let table = self.invocation_table(first, alpha, h, high);
        tiles
            .par_iter()
            .with_min_len(16)
            .fold(UnredAcc::default, |mut sum, (p, lanes)| {
                let w = low[offset + p];
                if w != F128::ZERO {
                    let coeff = self.coefficient(0, lanes, |d| apply_byte_table(&table, d));
                    sum.mac(w, coeff);
                }
                sum
            })
            .map(|sum| sum.reduce())
            .reduce(|| F128::ZERO, F128::xor)
    }

    fn copies(
        &self,
        start: usize,
        lanes: &[F128],
        uses: crate::r1cs::ColumnUses<'_>,
        ports: &[F128],
        weight: impl Fn(usize) -> F128,
    ) -> F128 {
        self.contract(start, lanes, uses.len(), CopyRun(uses, ports, weight))
    }

    fn indexed(
        &self,
        start: usize,
        lanes: &[F128],
        count: usize,
        pair: impl Fn(usize) -> (F128, F128),
    ) -> F128 {
        self.contract(start, lanes, count, Indexed(count, pair))
    }

    /// Each pair consists of the profile scale and the corresponding
    /// terminal weight. No intermediate vector indexed by invocation.
    fn contract(&self, start: usize, lanes: &[F128], count: usize, pairs: impl Pairs) -> F128 {
        let init = UnredAcc::default();
        // Amortize the column sums, polynomial product and byte table
        // over the full run. The M4 crossover is about 2K lane evaluations.
        const DIRECT_LANES: usize = 2048;
        let sum = if count * lanes.len() <= DIRECT_LANES {
            pairs.fold(init, |mut sum, a, weight| {
                if a != F128::ZERO && weight != F128::ZERO {
                    let mult = PrecompR::new(a);
                    let coeff = self.coefficient(start, lanes, |d| {
                        apply_byte_table(&self.common, mult.mul(d))
                    });
                    sum.mac(weight, coeff);
                }
                sum
            })
        } else {
            let table = self.lane_table(start, lanes);
            pairs.fold(init, |mut sum, a, weight| {
                sum.mac(weight, apply_byte_table(&table, a));
                sum
            })
        };
        sum.reduce()
    }
}

struct EqAxes {
    low: Vec<F128>,
    high: Vec<F128>,
}

/// Marginalize `eq` along a power-of-two stride in one pass.
/// Each factor sums to one even for Boolean challenges, so neither division
/// nor a pivot is needed.
fn marginalize_eq(eq: &[F128], stride: usize) -> EqAxes {
    let mut low = vec![F128::ZERO; stride];
    let high: Vec<_> = eq
        .chunks_exact(stride)
        .map(|chunk| {
            let mut h_acc = F128::ZERO;
            for (v, &x) in low.iter_mut().zip(chunk) {
                *v = v.xor(x);
                h_acc = h_acc.xor(x);
            }
            h_acc
        })
        .collect();
    EqAxes { low, high }
}

pub(crate) fn contract(
    circuit: &CircuitLayout,
    func: &PublicFunctional,
    rho: &[F128; 7],
    public: &[F128],
    h: &[F128],
    eq: &[F128],
) -> F128 {
    debug_assert!(eq.len().is_power_of_two());
    let e = eq.len().ilog2();
    let mask = eq.len() - 1;
    let weight = |m: usize| {
        if m < public.len() {
            // The public offset picks up the product of all fold challenges.
            eq[mask].mul(public[m])
        } else {
            h[m >> e].mul(eq[m & mask])
        }
    };
    let switch = Switch::new(rho);
    let ctx = LaneContext::new(func);
    // A packet prefix and a stride each depend only on their log size.
    // Keep the tables local to this challenge point.
    let local_eq = [const { OnceLock::new() }; usize::BITS as usize];
    let eq_axes = [const { OnceLock::new() }; usize::BITS as usize];

    // Start with the larger Recovery groups. Scratch belongs to a Rayon
    // job, so no worker retains a frame's tiles after verification.
    let frames = || {
        circuit
            .groups
            .par_iter()
            .rev()
            .with_max_len(1)
            .map(|g| {
                let chip = &circuit.defs[g.chip_idx];
                let cp = chip.packet_log as usize;
                let local = local_eq[cp].get_or_init(|| eq_table(&func.pkt_point[..cp]));
                let alpha = eq_range(&func.pkt_point[cp..], g.packet_base >> cp, g.invocations);
                let (prof, mut frame) = ctx.transpose(chip, local);
                for (words, len) in [(prof.whole64_words, 64), (prof.lo32_words, 32)] {
                    for (word, scale) in words {
                        let first = word % 2 * 64;
                        let lane = &mut frame.tile_mut(word / 2)[first..first + len];
                        for (v, &w) in lane.iter_mut().zip(&func.lane_weights) {
                            *v = v.xor(scale.mul(w));
                        }
                    }
                }
                let unit = if prof.d_pin0 == F128::ZERO {
                    F128::ZERO
                } else {
                    let scale = alpha.iter().copied().fold(F128::ZERO, F128::xor);
                    switch.indexed(0, &[prof.d_pin0], 1, |_| (scale, weight(0)))
                };
                let base = g.word_base / 2;
                let stride = chip.word_stride() / 2;
                let tiles = frame.active_words();
                // Amortize one table over the group's local tiles. Retain the
                // wordwise fallback for public offsets, tiny chips and
                // addresses that cross a stride boundary.
                if tiles.len() >= 8
                    && base >= public.len()
                    && stride <= eq.len()
                    && base % stride + chip.used_words.div_ceil(2) <= stride
                {
                    let axes =
                        eq_axes[stride.ilog2() as usize].get_or_init(|| marginalize_eq(eq, stride));
                    return unit.xor(switch.repeated_frame(tiles, base, &alpha, h, axes));
                }
                let body = tiles
                    .par_iter()
                    .with_min_len(8)
                    .map(|(p, d)| {
                        switch.indexed(0, d, alpha.len(), |i| {
                            (alpha[i], weight(base + i * stride + p))
                        })
                    })
                    .reduce(|| F128::ZERO, F128::xor);
                unit.xor(body)
            })
            .reduce(|| F128::ZERO, F128::xor)
    };

    let copies = || {
        let columns: Vec<_> = circuit
            .ports
            .columns()
            .expect("checked Recovery copy layout")
            .collect();
        let ports = eq_table_scaled(&func.port_point, func.delta);
        let (runs, unit_sum) = columns
            .into_par_iter()
            .map(|(kind, uses)| match kind {
                CopyColumn::Run { source, lane, len } => {
                    let first = lane as usize;
                    let v = switch.copies(
                        source as usize,
                        &func.lane_weights[first..first + len as usize],
                        uses,
                        &ports,
                        weight,
                    );
                    (v, F128::ZERO)
                }
                CopyColumn::Unit(mask) => {
                    // All unit terms address bit zero of the public unit word, so
                    // their scaled weights sum before the single L_rho switch.
                    let d = ctx.lane_sum(mask);
                    let a = uses.fold(F128::ZERO, |sum, p, _| sum.xor(ports[p]));
                    (F128::ZERO, a.mul(d))
                }
            })
            .reduce(
                || (F128::ZERO, F128::ZERO),
                |(r0, u0), (r1, u1)| (r0.xor(r1), u0.xor(u1)),
            );
        if unit_sum == F128::ZERO {
            runs
        } else {
            runs.xor(switch.indexed(0, &[unit_sum], 1, |_| (F128::ONE, weight(0))))
        }
    };
    let (a, b) = rayon::join(frames, copies);
    a.xor(b)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_frames_agree_with_wordwise_contraction() {
        let x = |i: usize| {
            let a = (i as u64 + 1).wrapping_mul(0x517cc1b727220a95);
            F128::new(a, a.rotate_left(17))
        };
        let switch = Switch::new(&std::array::from_fn(|i| x(i + 13)));
        let tiles: Vec<Tile> = [0, 1, 3, 4, 6, 8, 10, 12]
            .into_iter()
            .map(|p| (p, std::array::from_fn(|j| x(128 * p + j))))
            .collect();
        // Start near a block boundary, with a nonzero local offset. Include
        // Boolean coordinates so some low and high factors vanish exactly.
        for point in [
            std::array::from_fn::<_, 6, _>(x),
            [F128::ONE, F128::ZERO, x(2), x(3), F128::ZERO, F128::ONE],
        ] {
            let eq = crate::eq::eq_table_boolean(&point);
            for (stride, n) in [
                (16, 1),
                (16, 2),
                (16, 3),
                (16, 4),
                (32, 17),
                (16, 24),
                (64, 63),
            ] {
                let axes = marginalize_eq(&eq, stride);
                let base = eq.len() - stride + 3;
                let h: Vec<_> = (0..=n).map(|i| x(i + 100)).collect();
                let alpha: Vec<_> = (0..n).map(|i| x(i + 200)).collect();
                let expected = tiles.iter().fold(F128::ZERO, |acc, (p, lanes)| {
                    acc.xor(switch.indexed(0, lanes, n, |i| {
                        let a = alpha[i];
                        let m = base + i * stride + p;
                        (a, h[m / eq.len()].mul(eq[m % eq.len()]))
                    }))
                });
                assert_eq!(
                    switch.repeated_frame(&tiles, base, &alpha, &h, &axes),
                    expected
                );
            }
        }
    }

    #[test]
    fn switched_profiles_agree_with_lane_definition() {
        let x = |i: u64| F128::new(i.wrapping_mul(0x517cc1b727220a95), i * i + 1);
        let rho = std::array::from_fn(|i| x(i as u64 + 11));
        let switch = Switch::new(&rho);
        for (first, len, n) in [
            (0, 1, 1),
            (61, 7, 3),
            (73, 28, 12),
            (0, 128, 2),
            (0, 128, 16),
            (0, 128, 17),
            (73, 28, 80),
        ] {
            let lanes: Vec<_> = (0..len).map(|j| x(j as u64)).collect();
            let pair = |j: usize| (x(j as u64 + 100), x(j as u64 + 200));
            let expected = (0..n).map(pair).fold(F128::ZERO, |s, (a, w)| {
                lanes.iter().enumerate().fold(s, |s, (j, &d)| {
                    s.xor(w.mul(switch.tau[first + j]).mul(algebra::apply_switch_map(
                        FrobTables::global(),
                        &rho,
                        a.mul(d),
                    )))
                })
            });
            assert_eq!(switch.indexed(first, &lanes, n, pair), expected);
        }
    }

    /// Materialize the coefficients with the prover's independent port walk,
    /// then evaluate the terminal functional directly. The witness only affects
    /// the prover's initial claim, which this check discards.
    fn reference_contract(
        circuit: &CircuitLayout,
        func: &PublicFunctional,
        rho: &[F128; 7],
        public: &[F128],
        h: &[F128],
        eq: &[F128],
    ) -> F128 {
        let witness = PhaseBuffer::zeroed_field(circuit.num_words() / 2);
        let (_, prepared) = prepare_frobenius(circuit, WitnessView::dense(&witness), func);
        let coefficients = prepared.finish(rho);
        let mut sum = UnredAcc::default();
        for (m, &coefficient) in coefficients.iter().enumerate() {
            let weight = if m < public.len() {
                public[m].mul(eq[eq.len() - 1])
            } else {
                h[m / eq.len()].mul(eq[m % eq.len()])
            };
            sum.mac(coefficient, weight);
        }
        sum.reduce()
    }

    #[test]
    #[ignore = "needs the pinned circuits/recovery.iwk"]
    fn contract_matches_reference_on_recovery_circuit() -> Result<(), String> {
        let kernel = crate::r1cs::KernelCircuit::load("circuits/recovery.iwk")?;
        let mut circuit = kernel.into_layout();
        let masks = crate::outer::MaskSchedule::build();
        let _layout = crate::composition::CompositionLayout::compile(&mut circuit, &masks)?;
        let x = |i: u64| {
            let a = (i + 1).wrapping_mul(0x517cc1b727220a95);
            F128::new(a, a.rotate_left(17))
        };
        let public: Vec<_> = (0..circuit.public_words / 2)
            .map(|i| x(i as u64 + 11))
            .collect();
        // A shorter EQ table forces the wordwise fallback for large strides.
        for (boolean, fold_count) in [
            (false, masks.total_folds),
            (true, masks.total_folds),
            (true, 5),
        ] {
            let coord = |i: usize| {
                if boolean && i.is_multiple_of(2) {
                    if i.is_multiple_of(4) {
                        F128::ZERO
                    } else {
                        F128::ONE
                    }
                } else {
                    x(i as u64 + 7)
                }
            };
            let func = PublicFunctional {
                lane_weights: std::array::from_fn(|i| x(i as u64 + 100)),
                pkt_point: (0..circuit.packet_log as usize).map(coord).collect(),
                port_point: (0..circuit.port_log as usize)
                    .map(|i| coord(i + 3))
                    .collect(),
                beta: x(201),
                gamma: x(202),
                delta: x(203),
            };
            let rho = std::array::from_fn(|i| x(i as u64 + 300));
            let folds: Vec<_> = (0..fold_count)
                .map(|i| {
                    if boolean && i % 2 == 0 {
                        if i % 4 == 0 { F128::ZERO } else { F128::ONE }
                    } else {
                        x(i as u64 + 800)
                    }
                })
                .collect();
            let eq = crate::eq::eq_table_boolean(&folds);
            let h: Vec<_> = (0..circuit.num_words() / 2 / eq.len())
                .map(|i| x(i as u64 + 500))
                .collect();
            let expected = reference_contract(&circuit, &func, &rho, &public, &h, &eq);
            assert_eq!(contract(&circuit, &func, &rho, &public, &h, &eq), expected);
            let single = crate::composition::build_qos_pool(1)
                .install(|| contract(&circuit, &func, &rho, &public, &h, &eq));
            assert_eq!(single, expected);
        }
        Ok(())
    }
}
