//! Contract switched coefficients directly into the verifier's terminal functional.
//! A local lane vector d reused at scales a contributes
//!     `weight(m) * sum_j tau[j] * L_rho(a * d[j])`.
//! Summation commutes with the binary-linear switch. For a short run we use
//! the one shared L_rho table. A frequently reused profile warrants compiling
//! the entire map from a to the packed coefficient.
use super::{algebra::EncodedOmega, profile::TileScratch, *};
use crate::{
    field::{PrecompR, apply_u64_byte_table, build_byte_table, build_u64_byte_table},
    r1cs::{ColumnUses, CopyColumn},
};
use std::cell::RefCell;
use std::sync::OnceLock;

// Amortize the 128-bit transpose, polynomial product and byte table
// over the full run. The M4 crossover is about 2K lane evaluations.
const DIRECT_LANES: usize = 2048;

struct Switch {
    ft: &'static FrobTables,
    common: Box<[[F128; 256]; 16]>,
    encoded: EncodedOmega,
}

impl Switch {
    fn new(rho: &[F128; 7]) -> Self {
        let ft = FrobTables::global();
        let basis = switch_basis(ft, rho);
        Self {
            ft,
            common: build_byte_table(&basis),
            encoded: encode_omega(&basis),
        }
    }

    /// Combine the frame invocations once for all local words.
    ///
    /// Split each address at the stride boundary. Its terminal weight is
    /// w[i] * low[offset + p], where w[i] includes h and the high EQ
    /// factor for invocation i. By binary linearity, we can tabulate
    /// x -> sum_i w[i] L_rho(alpha[i] * x) and apply it to each local
    /// lane before multiplying by the low factor for word p.
    #[allow(clippy::too_many_arguments)]
    fn repeated_frame(
        &self,
        tiles: &[Tile],
        base: usize,
        stride: usize,
        alpha: &[F128],
        h: &[F128],
        low: &[F128],
        high: &[F128],
        table: &mut [[F128; 256]; 16],
    ) -> F128 {
        let first = base / stride;
        let offset = base % stride;
        // Column b sums w[i] over invocations with bit b set in alpha[i].
        // This is the same adjoint as in contract, with invocations in
        // place of lanes and the terminal weights in place of tau.
        let columns = subset_sum_6b_pairs(alpha.iter().enumerate().map(|(i, &a)| {
            let addr = first + i;
            (a, h[addr / high.len()].mul(high[addr % high.len()]))
        }));
        let image = tower_poly_mul_adj(&columns, &self.encoded);
        fill_byte_table(&image, table);
        let tbl: &[[F128; 256]; 16] = table;
        let eval_tile = |lanes: &[F128; 128]| {
            let mut coeff = UnredAcc::default();
            for (&d, &tau) in lanes.iter().zip(&self.ft.tau) {
                if d != F128::ZERO {
                    coeff.mac(tau, apply_byte_table(tbl, d));
                }
            }
            coeff.reduce()
        };
        if tiles.len() >= 128 && rayon::current_num_threads() > 1 {
            tiles
                .par_iter()
                .with_min_len(16)
                .map(|(p, lanes)| {
                    let w = low[offset + p];
                    if w == F128::ZERO {
                        F128::ZERO
                    } else {
                        w.mul(eval_tile(lanes))
                    }
                })
                .reduce(|| F128::ZERO, F128::xor)
        } else {
            let mut sum = UnredAcc::default();
            for (p, lanes) in tiles {
                let w = low[offset + p];
                if w != F128::ZERO {
                    sum.mac(w, eval_tile(lanes));
                }
            }
            sum.reduce()
        }
    }

    /// Each pair consists of the profile scale and the corresponding
    /// terminal weight. No intermediate vector indexed by invocation.
    fn contract(
        &self,
        start: usize,
        lanes: &[F128],
        count: usize,
        pairs: impl Iterator<Item = (F128, F128)>,
    ) -> F128 {
        let mut sum = UnredAcc::default();
        if count * lanes.len() <= DIRECT_LANES {
            let dual = &self.ft.tau[start..start + lanes.len()];
            for (a, weight) in pairs {
                if a == F128::ZERO || weight == F128::ZERO {
                    continue;
                }
                let a_pre = PrecompR::new(a);
                let mut coeff = UnredAcc::default();
                for (&d, &tau) in lanes.iter().zip(dual) {
                    if d != F128::ZERO {
                        coeff.mac(tau, apply_byte_table(&self.common, a_pre.mul(d)));
                    }
                }
                sum.mac(weight, coeff.reduce());
            }
        } else {
            let mut tile = [F128::ZERO; 128];
            tile[start..start + lanes.len()].copy_from_slice(lanes);
            let image = tower_poly_mul_adj(&self.ft.dual_bit_columns(&tile), &self.encoded);
            TLS_BYTE_TBL.with(|cell| {
                let mut table = cell.borrow_mut();
                fill_byte_table(&image, &mut table);
                for (a, weight) in pairs {
                    sum.mac(weight, apply_byte_table(&table, a));
                }
            });
        }
        sum.reduce()
    }

    /// Specialized internal-iteration contraction for a compiled copy column.
    fn contract_column(
        &self,
        start: usize,
        lanes: &[F128],
        uses: &ColumnUses<'_>,
        ports: &[F128],
        weight: impl Fn(usize) -> F128,
    ) -> F128 {
        let mut sum = UnredAcc::default();
        if uses.len() * lanes.len() <= DIRECT_LANES {
            let dual = &self.ft.tau[start..start + lanes.len()];
            uses.for_each_pair(|p, m| {
                let a = ports[p];
                let w = weight(m);
                if a == F128::ZERO || w == F128::ZERO {
                    return;
                }
                let a_pre = PrecompR::new(a);
                let mut coeff = UnredAcc::default();
                for (&d, &tau) in lanes.iter().zip(dual) {
                    if d != F128::ZERO {
                        coeff.mac(tau, apply_byte_table(&self.common, a_pre.mul(d)));
                    }
                }
                sum.mac(w, coeff.reduce());
            });
        } else {
            let mut tile = [F128::ZERO; 128];
            tile[start..start + lanes.len()].copy_from_slice(lanes);
            let image = tower_poly_mul_adj(&self.ft.dual_bit_columns(&tile), &self.encoded);
            TLS_BYTE_TBL.with(|cell| {
                let mut table = cell.borrow_mut();
                fill_byte_table(&image, &mut table);
                uses.for_each_pair(|p, m| {
                    sum.mac(weight(m), apply_byte_table(&table, ports[p]));
                });
            });
        }
        sum.reduce()
    }
}

/// Marginalize `eq` along a power-of-two stride in one pass.
/// Each factor sums to one even for Boolean challenges, so neither division
/// nor a pivot is needed.
fn marginalize_eq(eq: &[F128], stride: usize) -> (Vec<F128>, Vec<F128>) {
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
    (low, high)
}

thread_local! {
    static TLS_EVAL_SCRATCH: RefCell<(Option<TileScratch>, Option<Box<[[F128; 256]; 16]>>)> =
        RefCell::new((None, None));
}

/// Temporarily take the thread-local scratch and byte table so nested Rayon
/// work-stealing on the same thread never hits a re-entrant `RefCell` borrow.
fn with_eval_scratch<R>(
    circuit: &CircuitLayout,
    f: impl FnOnce(&mut TileScratch, &mut [[F128; 256]; 16]) -> R,
) -> R {
    let (mut scratch_opt, mut table_opt) = TLS_EVAL_SCRATCH.with(|cell| {
        let mut slot = cell.borrow_mut();
        (slot.0.take(), slot.1.take())
    });
    let scratch = scratch_opt.get_or_insert_with(TileScratch::new);
    scratch.ensure_circuit(circuit);
    let table = table_opt.get_or_insert_with(|| Box::new([[F128::ZERO; 256]; 16]));
    let out = f(scratch, table);
    TLS_EVAL_SCRATCH.with(|cell| {
        let mut slot = cell.borrow_mut();
        if slot.0.is_none() {
            slot.0 = scratch_opt;
        }
        if slot.1.is_none() {
            slot.1 = table_opt;
        }
    });
    out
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
    let w_table = build_u64_byte_table(&func.lane_weights);
    let local_eq: [OnceLock<Vec<F128>>; 32] = std::array::from_fn(|_| OnceLock::new());
    let eq_axes: [OnceLock<(Vec<F128>, Vec<F128>)>; 32] = std::array::from_fn(|_| OnceLock::new());

    // Dispatch heaviest groups first (`rev().with_max_len(1)`) so large chips
    // at the tail of `circuit.groups` start immediately across all workers,
    // while each worker reuses its thread-local scratch without page-fault churn.
    let frames = || {
        circuit
            .groups
            .par_iter()
            .rev()
            .with_max_len(1)
            .map(|g| {
                with_eval_scratch(circuit, |scratch, table| {
                    let chip = &circuit.defs[g.chip_idx];
                    let cp = chip.packet_log as usize;
                    let local = local_eq[cp].get_or_init(|| eq_table(&func.pkt_point[..cp]));
                    let alpha = eq_range(&func.pkt_point[cp..], g.packet_base >> cp, g.invocations);
                    let prof = ctx.transpose(chip, local, scratch);
                    for (words, len) in [(prof.whole64_words, 64), (prof.lo32_words, 32)] {
                        for (word, scale) in words {
                            let first = word % 2 * 64;
                            let lane = &mut scratch.tile_mut(word / 2)[first..first + len];
                            for (v, &w) in lane.iter_mut().zip(&func.lane_weights) {
                                *v = v.xor(scale.mul(w));
                            }
                        }
                    }
                    let unit = if prof.d_pin0 == F128::ZERO {
                        F128::ZERO
                    } else {
                        let scale = alpha.iter().copied().fold(F128::ZERO, F128::xor);
                        switch.contract(0, &[prof.d_pin0], 1, std::iter::once((scale, weight(0))))
                    };
                    let base = g.word_base / 2;
                    let stride = chip.word_stride() / 2;
                    let tiles = scratch.active_words();
                    // Amortize one table over the group's local tiles. Retain the
                    // wordwise fallback for public offsets, tiny chips and
                    // addresses that cross a stride boundary.
                    if tiles.len() >= 8
                        && base >= public.len()
                        && stride <= eq.len()
                        && base % stride + chip.used_words.div_ceil(2) <= stride
                    {
                        let (low, high) = eq_axes[stride.ilog2() as usize]
                            .get_or_init(|| marginalize_eq(eq, stride));
                        return unit.xor(
                            switch.repeated_frame(tiles, base, stride, &alpha, h, low, high, table),
                        );
                    }
                    let body = tiles
                        .par_iter()
                        .with_min_len(8)
                        .map(|(p, d)| {
                            switch.contract(
                                0,
                                d,
                                alpha.len(),
                                alpha
                                    .iter()
                                    .enumerate()
                                    .map(|(i, &a)| (a, weight(base + i * stride + p))),
                            )
                        })
                        .reduce(|| F128::ZERO, F128::xor);
                    unit.xor(body)
                })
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
                    let v = switch.contract_column(
                        source as usize,
                        &func.lane_weights[first..first + len as usize],
                        &uses,
                        &ports,
                        weight,
                    );
                    (v, F128::ZERO)
                }
                CopyColumn::Unit(mask) => {
                    // All unit terms address bit zero of the public unit word, so
                    // their scaled weights sum before the single L_rho switch.
                    let d = apply_u64_byte_table(&w_table, mask);
                    let mut a = F128::ZERO;
                    uses.for_each_pair(|p, _| a = a.xor(ports[p]));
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
            runs.xor(switch.contract(0, &[unit_sum], 1, std::iter::once((F128::ONE, weight(0)))))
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
        let mut table = Box::new([[F128::ZERO; 256]; 16]);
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
                let (low, high) = marginalize_eq(&eq, stride);
                let base = eq.len() - stride + 3;
                let h: Vec<_> = (0..=n).map(|i| x(i + 100)).collect();
                let alpha: Vec<_> = (0..n).map(|i| x(i + 200)).collect();
                let expected = tiles.iter().fold(F128::ZERO, |acc, (p, lanes)| {
                    let pairs = alpha.iter().enumerate().map(|(i, &a)| {
                        let m = base + i * stride + p;
                        (a, h[m / eq.len()].mul(eq[m % eq.len()]))
                    });
                    acc.xor(switch.contract(0, lanes, n, pairs))
                });
                assert_eq!(
                    switch
                        .repeated_frame(&tiles, base, stride, &alpha, &h, &low, &high, &mut table),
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
            let pairs = (0..n).map(|j| (x(j as u64 + 100), x(j as u64 + 200)));
            let expected = pairs.clone().fold(F128::ZERO, |s, (a, w)| {
                lanes.iter().enumerate().fold(s, |s, (j, &d)| {
                    s.xor(
                        w.mul(switch.ft.tau[first + j])
                            .mul(algebra::apply_switch_map(switch.ft, &rho, a.mul(d))),
                    )
                })
            });
            assert_eq!(switch.contract(first, &lanes, n, pairs), expected);
        }
    }

    /// Reference implementation of the previous verifier contraction using
    /// `LaneContext::transpose`, wordwise `Switch::contract`, and `ColumnUses::pairs`.
    fn reference_contract(
        circuit: &CircuitLayout,
        func: &PublicFunctional,
        rho: &[F128; 7],
        public: &[F128],
        h: &[F128],
        eq: &[F128],
    ) -> F128 {
        let e = eq.len().ilog2();
        let mask = eq.len() - 1;
        let weight = |m: usize| {
            if m < public.len() {
                eq[mask].mul(public[m])
            } else {
                h[m >> e].mul(eq[m & mask])
            }
        };
        let switch = Switch::new(rho);
        let ctx = LaneContext::new(func);
        let mut scratch = TileScratch::new();
        scratch.ensure_circuit(circuit);
        let mut total = F128::ZERO;
        for g in &circuit.groups {
            let chip = &circuit.defs[g.chip_idx];
            let cp = chip.packet_log as usize;
            let local = eq_table(&func.pkt_point[..cp]);
            let alpha = eq_range(&func.pkt_point[cp..], g.packet_base >> cp, g.invocations);
            let prof = ctx.transpose(chip, &local, &mut scratch);
            for (words, len) in [(prof.whole64_words, 64), (prof.lo32_words, 32)] {
                for (word, scale) in words {
                    let first = word % 2 * 64;
                    let lane = &mut scratch.tile_mut(word / 2)[first..first + len];
                    for (v, &w) in lane.iter_mut().zip(&func.lane_weights) {
                        *v = v.xor(scale.mul(w));
                    }
                }
            }
            if prof.d_pin0 != F128::ZERO {
                let scale = alpha.iter().copied().fold(F128::ZERO, F128::xor);
                total = total.xor(switch.contract(
                    0,
                    &[prof.d_pin0],
                    1,
                    std::iter::once((scale, weight(0))),
                ));
            }
            let base = g.word_base / 2;
            let stride = chip.word_stride() / 2;
            for (p, d) in scratch.active_words() {
                total = total.xor(
                    switch.contract(
                        0,
                        d,
                        alpha.len(),
                        alpha
                            .iter()
                            .enumerate()
                            .map(|(i, &a)| (a, weight(base + i * stride + p))),
                    ),
                );
            }
        }
        let ports = eq_table_scaled(&func.port_point, func.delta);
        for (kind, uses) in circuit.ports.columns().expect("compiled copy columns") {
            let v = match kind {
                CopyColumn::Run { source, lane, len } => {
                    let first = lane as usize;
                    switch.contract(
                        source as usize,
                        &func.lane_weights[first..first + len as usize],
                        uses.len(),
                        uses.pairs().map(|(p, m)| (ports[p], weight(m))),
                    )
                }
                CopyColumn::Unit(mut mask) => {
                    let mut d = F128::ZERO;
                    while mask != 0 {
                        d = d.xor(func.lane_weights[mask.trailing_zeros() as usize]);
                        mask &= mask - 1;
                    }
                    let a = uses
                        .pairs()
                        .fold(F128::ZERO, |acc, (p, _)| acc.xor(ports[p]));
                    switch.contract(0, &[d], 1, std::iter::once((a, weight(0))))
                }
            };
            total = total.xor(v);
        }
        total
    }

    #[test]
    #[ignore = "needs the pinned circuits/recovery.iwk"]
    fn contract_matches_reference_on_recovery_circuit() -> Result<(), String> {
        let kernel = crate::r1cs::KernelCircuit::load("circuits/recovery.iwk")?;
        let mut circuit = kernel.into_layout();
        let masks =
            crate::outer::MaskSchedule::build(crate::outer::WORD_LOG, &crate::outer::mask_specs())?;
        let _layout = crate::composition::CompositionLayout::compile(&mut circuit, &masks)?;
        for (_, uses) in circuit.ports.columns().unwrap() {
            let expected: Vec<_> = uses.pairs().collect();
            let mut got = Vec::with_capacity(expected.len());
            uses.for_each_pair(|p, m| got.push((p, m)));
            assert_eq!(got, expected);
        }
        let x = |i: u64| {
            let a = (i + 1).wrapping_mul(0x517cc1b727220a95);
            F128::new(a, a.rotate_left(17))
        };
        let public: Vec<_> = (0..circuit.public_words / 2)
            .map(|i| x(i as u64 + 11))
            .collect();
        let h: Vec<_> = (0..crate::outer::TERMINAL)
            .map(|i| x(i as u64 + 500))
            .collect();
        for boolean in [false, true] {
            let coord = |i: usize| {
                if boolean && i % 2 == 0 {
                    if i % 4 == 0 { F128::ZERO } else { F128::ONE }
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
            let folds: Vec<_> = (0..masks.total_folds)
                .map(|i| {
                    if boolean && i % 2 == 0 {
                        if i % 4 == 0 { F128::ZERO } else { F128::ONE }
                    } else {
                        x(i as u64 + 800)
                    }
                })
                .collect();
            let eq = crate::eq::eq_table_boolean(&folds);
            let expected = reference_contract(&circuit, &func, &rho, &public, &h, &eq);
            assert_eq!(contract(&circuit, &func, &rho, &public, &h, &eq), expected);
            let single = crate::composition::build_qos_pool(1)
                .install(|| contract(&circuit, &func, &rho, &public, &h, &eq));
            assert_eq!(single, expected);
        }
        // Also exercise the `stride > eq.len()` fallback path on the full circuit.
        let func = PublicFunctional {
            lane_weights: std::array::from_fn(|i| x(i as u64 + 100)),
            pkt_point: (0..circuit.packet_log as usize)
                .map(|i| {
                    if i % 2 == 0 {
                        F128::ONE
                    } else {
                        x(i as u64 + 7)
                    }
                })
                .collect(),
            port_point: (0..circuit.port_log as usize)
                .map(|i| {
                    if i % 2 == 0 {
                        F128::ZERO
                    } else {
                        x(i as u64 + 9)
                    }
                })
                .collect(),
            beta: x(201),
            gamma: x(202),
            delta: x(203),
        };
        let rho = std::array::from_fn(|i| x(i as u64 + 300));
        let small_eq = crate::eq::eq_table_boolean(&[F128::ONE, F128::ZERO, x(9), x(10), x(11)]);
        let big_h: Vec<_> = (0..(circuit.num_words() / 2) / small_eq.len())
            .map(|i| x(i as u64 + 900))
            .collect();
        assert_eq!(
            contract(&circuit, &func, &rho, &public, &big_h, &small_eq),
            reference_contract(&circuit, &func, &rho, &public, &big_h, &small_eq)
        );
        Ok(())
    }
}
