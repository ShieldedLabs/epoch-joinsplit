//! Independent full-view check on the actual public Recovery tape. Only
//! the reverse solver depends on the reduced matrices. The forward check
//! below sees just the original points, challenges, weights and encoders.
use super::*;
use crate::{
    eq::{eq_table_boolean, monomial_weights_gf64},
    outer::{
        Key, TERMINAL, WORD_LEN,
        layout::MaskWeights,
        probes::{dot, endpoints},
    },
    sumcheck::{fold_layer_in_place, sum_linear_pairs},
};

struct Step {
    q: Row,
    anchors: Vec<Row>,
    fresh: Vec<Row>,
    pending: Vec<Row>,
    incoming: Vec<Vec<u64>>,
    r: F128,
}

#[derive(Default)]
pub(super) struct Tape {
    steps: Vec<Step>,
    rounds: Vec<Round>,
    queries: Vec<Vec<usize>>,
}

impl Audit {
    pub(in crate::outer) fn capture(
        &mut self,
        q: &[F128],
        anchors: &[Evaluation],
        fresh: &[Row],
        r: F128,
    ) {
        self.replay.steps.push(Step {
            q: q.to_vec(),
            anchors: anchors.iter().map(|a| a.point.clone()).collect(),
            fresh: fresh.to_vec(),
            pending: self.pending.clone(),
            incoming: self.incoming.clone(),
            r,
        });
    }

    pub(in crate::outer) fn replay(self, weights: &MaskWeights) -> Result<(), String> {
        let key = Key::new(&[], weights.schedule).ok_or("invalid RS schedule")?;
        let tape = self.replay;
        if tape.steps.len() != 13 || tape.rounds.len() != 13 || tape.queries.len() != 3 {
            return Err("incomplete privacy tape".into());
        }
        // Draw only after freezing the whole tape. The installed q differs
        // from the bridge form only on the reserved mask addresses.
        let mut form = tape.steps[0].q.clone();
        for i in weights.schedule.marked_addresses() {
            form[i] = F128::ZERO;
        }
        let mut delta = vec![F128::ZERO; WORD_LEN];
        let mut buf = [0u8; 16384];
        for block in delta.chunks_mut(buf.len() / 16) {
            getrandom::fill(&mut buf).map_err(|_| "privacy trial randomness unavailable")?;
            for (v, b) in F128::words_mut(block).iter_mut().zip(buf.chunks_exact(8)) {
                *v = u64::from_le_bytes(b.try_into().unwrap());
            }
        }
        if let Some(j) = form.iter().position(|&a| a != F128::ZERO) {
            delta[j] = delta[j].xor(form[j].inv().unwrap().mul(dot(&form, &delta)));
        }
        if dot(&form, &delta) != F128::ZERO
            || !tape.check(&key, weights, delta, false)
            || !tape.check(&key, weights, vec![F128::ZERO; WORD_LEN], true)
        {
            return Err("RSM2 full-view privacy trial failed".into());
        }
        #[cfg(test)]
        eprintln!("RSM2 full-view trial passed, including all three RS trees");
        Ok(())
    }
}

// Solve a rectangular full-rank system with unused variables set to zero.
fn solve(mut a: Vec<Row>, mut y: Row) -> Option<Row> {
    if a.len() != y.len() {
        return None;
    }
    let mut x = vec![F128::ZERO; a[0].len()];
    let mut pivot = Vec::new();
    for j in 0..x.len() {
        let i = pivot.len();
        if i == a.len() {
            break;
        }
        let Some(k) = (i..a.len()).find(|&k| a[k][j] != F128::ZERO) else {
            continue;
        };
        a.swap(i, k);
        y.swap(i, k);
        let inv = a[i][j].inv().unwrap();
        for v in &mut a[i][j..] {
            *v = v.mul(inv);
        }
        y[i] = y[i].mul(inv);
        let (top, rest) = a.split_at_mut(i + 1);
        for (k, row) in rest.iter_mut().enumerate() {
            let c = row[j];
            y[i + 1 + k] = y[i + 1 + k].xor(c.mul(y[i]));
            for (v, &u) in row[j..].iter_mut().zip(&top[i][j..]) {
                *v = v.xor(c.mul(u));
            }
        }
        pivot.push(j);
    }
    if pivot.len() != y.len() {
        return None;
    }
    for (i, j) in pivot.into_iter().enumerate().rev() {
        x[j] = y[i].xor(dot(&a[i], &x));
    }
    Some(x)
}

fn encoded(w: &[F128], coords: &[u64]) -> F128 {
    w.iter()
        .zip(monomial_weights_gf64(coords))
        .fold(F128::ZERO, |v, (&a, b)| v.xor(a.mul_gf64(b)))
}

impl Step {
    fn lift(&self, next: &[F128], d: &[F128]) -> Row {
        next.iter()
            .zip(d)
            .flat_map(|(&w, &s)| {
                let e = w.xor(self.r.mul(s));
                [e, e.xor(s)]
            })
            .collect()
    }

    // Side observations in the same normalization as Audit::record.
    fn rhs(&self, next: &[F128], d: &[F128]) -> Row {
        let w = self.lift(next, d);
        let [g0, _, g2] = sum_linear_pairs(&w, &self.q, true);
        let a = g0.mul(self.r.inv().unwrap());
        let mut y = vec![a, g2.xor(a)];
        for p in &self.pending {
            y.push(dot(&w, &eq_table_boolean(p)).mul(self.r.xor(p[0]).inv().unwrap()));
        }
        for p in &self.anchors {
            y.push(dot(d, &eq_table_boolean(&p[1..])));
        }
        for p in &self.fresh {
            y.push(dot(d, &eq_table_boolean(p)));
        }
        for pair in self.incoming.chunk_by(|a, b| a[1..] == b[1..]) {
            let p = &pair[0];
            if pair.len() == 2 {
                y.push(encoded(d, &p[1..]));
            } else {
                let scale = self.r.xor(self.r.xor(F128::ONE).mul_gf64(p[0]));
                y.push(encoded(&w, p).mul(scale.inv().unwrap()));
            }
        }
        y
    }
}

impl Tape {
    pub(super) fn open(&mut self, pos: &[usize], rounds: &[Round]) {
        self.queries.push(pos.to_vec());
        self.rounds.extend_from_slice(rounds);
    }

    fn reverse(&self, key: &Key, mut delta: Row, hidden: bool) -> Option<Row> {
        let mut odd = Vec::new();
        for step in &self.steps {
            odd.push(delta.iter().skip(1).step_by(2).copied().collect::<Row>());
            fold_layer_in_place(&mut delta, step.r, true);
        }
        let mut next = vec![F128::ZERO; TERMINAL];
        let mut i = self.steps.len();
        for (code, pos) in key.encoders.iter().zip(&self.queries).rev() {
            let t = pos.len();
            let start = i - code.shape.fresh.len();
            let n = self.rounds[start..i]
                .iter()
                .map(|b| b.count.div_ceil(b.lanes))
                .max()
                .unwrap();
            // Append I so the right block also interpolates arbitrary values.
            let h = interpolation(
                pos.iter()
                    .enumerate()
                    .map(|(k, &x)| {
                        let p = code.domain.coords(x, 0, code.domain.tw.len());
                        let mut v = basis(&p, n);
                        v.extend((0..t).map(|j| u64::from(k == j)));
                        v
                    })
                    .collect(),
            )?;
            while i > start {
                i -= 1;
                let step = &self.steps[i];
                let b = &self.rounds[i];
                let m = b.lanes;
                let mut d = vec![F128::ZERO; next.len()];
                let inv = step.r.xor(F128::ONE).inv().unwrap();
                for j in b.count..d.len() {
                    d[j] = odd[i][j].xor(next[j]).mul(inv);
                }
                if hidden && i == start {
                    d[m * t + m - 1] = F128::ONE;
                }
                for lane in 0..m {
                    let coeff: Row = d.iter().skip(lane).step_by(m).copied().collect();
                    let values: Row = pos
                        .iter()
                        .map(|&x| code.terminal_value(&coeff, x))
                        .collect();
                    for (k, line) in h.iter().enumerate() {
                        d[m * k + lane] = values
                            .iter()
                            .zip(&line[n..])
                            .fold(F128::ZERO, |s, (&v, &a)| s.xor(v.mul_gf64(a)));
                    }
                }
                let cols: Vec<_> = (m * t..b.count)
                    .filter(|j| i != start || j % m != m - 1)
                    .collect();
                let x = solve(b.residual(&h, &cols), step.rhs(&next, &d))?;
                for (&j, v) in cols.iter().zip(x) {
                    d[j] = d[j].xor(v);
                    for (k, line) in h.iter().enumerate() {
                        let a = m * k + j % m;
                        d[a] = d[a].xor(v.mul_gf64(line[j / m]));
                    }
                }
                next = step.lift(&next, &d);
            }
        }
        Some(next)
    }

    fn check(&self, key: &Key, weights: &MaskWeights, delta: Row, hidden: bool) -> bool {
        let Some(mut w) = self.reverse(key, delta.clone(), hidden) else {
            return false;
        };
        // The solver returns d + scatter(r). Check support independently
        // against the actual mask enumeration, then check the entire view.
        if w.len() != WORD_LEN || weights.evaluate(|j| w[j]) != F128::ZERO {
            return false;
        }
        let mut difference = delta;
        for j in weights.schedule.marked_addresses() {
            difference[j] = w[j];
        }
        if difference != w {
            return false;
        }
        let mut steps = self.steps.iter();
        for (code, pos) in key.encoders.iter().zip(&self.queries) {
            if pos.len() != code.shape.queries
                || !pos.windows(2).all(|p| p[0] < p[1])
                || pos.last().is_none_or(|&j| j >= code.shape.n())
                || !code.check_leaves(&w, pos, hidden)
            {
                return false;
            }
            for _ in code.shape.fresh {
                let Some(step) = steps.next() else {
                    return false;
                };
                let [a, _, c] = sum_linear_pairs(&w, &step.q, true);
                if a != F128::ZERO || c != F128::ZERO {
                    return false;
                }
                for p in &step.anchors {
                    let ends = endpoints(&w, &[p[1..].to_vec()]);
                    if ends[0] != ends[1] || ends[0] != F128::ZERO {
                        return false;
                    }
                }
                if endpoints(&w, &step.fresh).iter().any(|&v| v != F128::ZERO) {
                    return false;
                }
                fold_layer_in_place(&mut w, step.r, true);
            }
        }
        steps.next().is_none() && w == [F128::ZERO; TERMINAL]
    }
}
