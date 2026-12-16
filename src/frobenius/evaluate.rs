//! Contract switched coefficients directly into the verifier's terminal functional.
//! A local lane vector d reused at scales a contributes
//!     `weight(m) * sum_j tau[j] * L_rho(a * d[j])`.
//! Summation commutes with the binary-linear switch. For a short run we use
//! the one shared L_rho table. A frequently reused profile warrants compiling
//! the entire map from a to the packed coefficient.
use super::{algebra::EncodedOmega, profile::TileScratch, *};
use crate::{field::build_byte_table, r1cs::CopyColumn};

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
        // Amortize the 128-bit transpose, polynomial product and byte table
        // over the full run. The M4 crossover is about 2K lane evaluations.
        const DIRECT_LANES: usize = 2048;
        if count * lanes.len() <= DIRECT_LANES {
            let dual = &self.ft.tau[start..start + lanes.len()];
            for (a, weight) in pairs {
                let mut coeff = UnredAcc::default();
                for (&d, &tau) in lanes.iter().zip(dual) {
                    if d != F128::ZERO {
                        coeff.mac(tau, apply_byte_table(&self.common, a.mul(d)));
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
}

pub(crate) fn contract(
    circuit: &CircuitLayout,
    func: &PublicFunctional,
    rho: &[F128; 7],
    weight: impl Fn(usize) -> F128 + Sync,
) -> F128 {
    let switch = Switch::new(rho);
    let ctx = LaneContext::new(func);
    // Each worker owns its scratch while nested jobs borrow the active tiles.
    // This keeps the local transpose and its uses together without cloning tiles.
    let frames = || {
        circuit
            .groups
            .par_iter()
            .map_init(
                || {
                    let mut s = TileScratch::new();
                    s.ensure_circuit(circuit);
                    s
                },
                |scratch, g| {
                    let chip = &circuit.defs[g.chip_idx];
                    let cp = chip.packet_log as usize;
                    let local = eq_table(&func.pkt_point[..cp]);
                    let alpha = eq_range(&func.pkt_point[cp..], g.packet_base >> cp, g.invocations);
                    let prof = ctx.transpose(chip, &local, scratch);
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
                    let body = scratch
                        .active_words()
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
                },
            )
            .reduce(|| F128::ZERO, F128::xor)
    };

    let copies = || {
        let columns: Vec<_> = circuit
            .ports
            .columns()
            .expect("checked Recovery copy layout")
            .collect();
        let ports = eq_table_scaled(&func.port_point, func.delta);
        columns
            .into_par_iter()
            .map(|(kind, uses)| {
                let pairs = uses.pairs().map(|(p, m)| (ports[p], weight(m)));
                match kind {
                    CopyColumn::Run { source, lane, len } => {
                        let first = lane as usize;
                        switch.contract(
                            source as usize,
                            &func.lane_weights[first..first + len as usize],
                            uses.len(),
                            pairs,
                        )
                    }
                    CopyColumn::Unit(mut mask) => {
                        // All these terms address the same public unit bit.
                        let mut d = F128::ZERO;
                        while mask != 0 {
                            d = d.xor(func.lane_weights[mask.trailing_zeros() as usize]);
                            mask &= mask - 1;
                        }
                        let a = pairs.fold(F128::ZERO, |acc, (a, _)| acc.xor(a));
                        switch.contract(0, &[d], 1, std::iter::once((a, weight(0))))
                    }
                }
            })
            .reduce(|| F128::ZERO, F128::xor)
    };
    let (a, b) = rayon::join(frames, copies);
    a.xor(b)
}

#[cfg(test)]
mod tests {
    use super::*;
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
}
