//! Fix one mask, then check that the other 2247 map bijectively to the
//! 2247 independent wire fields. The same elimination recovers the unique
//! direction with zero view and reserved coordinate one (up to scaling).
use super::{MaskSchedule, encoder::Encoder, probes::Evaluation};
type Row = Vec<F128>;
#[cfg(test)]
mod replay;
use crate::{
    F128,
    eq::eq_table_boolean,
    field::{PrecompR, dot, gf64_inv, gf64_mul},
    outer::{Key, STAGES, TERMINAL, layout::MaskWeights},
};

pub(super) struct Audit {
    #[cfg(test)]
    replay: replay::Tape,
    stages: Vec<Block>,
    pending: Vec<Row>,
}

#[derive(Default)]
struct Block {
    // Sorted addresses of active coefficients at this stage's entry.
    indices: Vec<usize>,
    forms: Vec<Row>,
    folds: Row,
    positions: Vec<usize>,
}

// Evaluate the equality table only at the active indices.
fn equality_at(p: &[F128]) -> impl Fn(usize) -> F128 + use<> {
    let bits = p.len() / 2;
    let lo = eq_table_boolean(&p[..bits]);
    let hi = eq_table_boolean(&p[bits..]);
    move |j| lo[j & (lo.len() - 1)].mul(hi[j >> bits])
}

impl Audit {
    pub(super) fn new(masks: &MaskSchedule) -> Self {
        Self {
            #[cfg(test)]
            replay: replay::Tape::default(),
            stages: vec![Block {
                indices: masks.marked_addresses().collect(),
                ..Default::default()
            }],
            pending: Vec::new(),
        }
    }

    pub(super) fn record(
        &mut self,
        q: &[F128],
        anchors: &[Evaluation],
        fresh: &[Row],
        r: F128,
    ) -> Result<(), String> {
        #[cfg(test)]
        self.replay.capture(q, anchors, fresh, r);
        let shape = STAGES[self.stages.len() - 1];
        let stage = self.stages.last_mut().unwrap();
        let i = stage.folds.len();
        if r == F128::ZERO
            || r == F128::ONE
            || q.len() != (shape.k * shape.width()) >> i
            || anchors.len() != shape.anchors
            || shape.fresh.get(i) != Some(&fresh.len())
        {
            return Err("invalid bijective fold".into());
        }
        // Pull each observation back through exactly the folds already made.
        let lambda = eq_table_boolean(&stage.folds);
        let add = |form: &dyn Fn(usize) -> F128| {
            stage
                .indices
                .iter()
                .map(|&j| lambda[j & (lambda.len() - 1)].mul(form(j >> i)))
                .collect::<Row>()
        };
        stage
            .forms
            .push(add(&|k| if k & 1 == 0 { q[k] } else { F128::ZERO }));
        stage.forms.push(add(&|k| q[k].xor(q[k ^ 1])));
        for p in self.pending.drain(..) {
            stage.forms.push(add(&equality_at(&p)));
        }
        for p in anchors
            .iter()
            .map(|a| &a.point[1..])
            .chain(fresh.iter().map(Vec::as_slice))
        {
            let eq = equality_at(p);
            stage.forms.push(add(&|k| eq(k >> 1)));
        }
        // A fresh pair is a slope plus one projected evaluation. Anchors
        // only retire at stage exit. The last 32 projections and 96 tail
        // fields are already checked by terminal::exchange.
        self.pending.extend_from_slice(fresh);
        if i + 1 == shape.fresh.len() {
            self.pending
                .extend(anchors.iter().map(|a| a.point[1..].to_vec()));
        }
        stage.folds.push(r);
        Ok(())
    }

    pub(super) fn open(&mut self, code: &Encoder, pos: &[usize]) -> Result<(), String> {
        let s = self.stages.len() - 1;
        let stage = &mut self.stages[s];
        if code.id as usize != s
            || stage.folds.len() != code.shape.fresh.len()
            || pos.len() != code.shape.queries
            || pos.windows(2).any(|x| x[0] >= x[1])
            || pos.last().is_none_or(|&x| x >= code.shape.n())
        {
            return Err("invalid bijective openings".into());
        }
        #[cfg(test)]
        self.replay.queries.push(pos.to_vec());
        stage.positions = pos.to_vec();
        if s + 1 < STAGES.len() {
            let w = code.shape.width();
            let indices: Vec<_> = stage
                .indices
                .iter()
                .filter(|&&k| k % w == 0)
                .map(|k| k / w)
                .collect();
            // Inherited values use the previous domain. Charge each once.
            let forms = pos
                .iter()
                .map(|&x| {
                    let p = code.domain.coords(x, 0, code.domain.tw.len());
                    let bits = p.len() / 2;
                    let lo = basis(&p[..bits], 1 << bits);
                    let hi = basis(&p[bits..], 1 << (p.len() - bits));
                    indices
                        .iter()
                        .map(|&j| F128::from_gf64(gf64_mul(lo[j & (lo.len() - 1)], hi[j >> bits])))
                        .collect()
                })
                .collect();
            self.stages.push(Block {
                indices,
                forms,
                ..Default::default()
            });
        }
        Ok(())
    }

    pub(super) fn finish(self, key: &Key, weights: &MaskWeights) -> Result<(), String> {
        if self.stages.len() != 3 || self.pending.len() != 32 {
            return Err("incomplete bijective tape".into());
        }
        let mut direction = vec![F128::ZERO; TERMINAL];
        for (stage, code) in self.stages.into_iter().zip(&key.encoders).rev() {
            direction = stage.lift(code, &direction)?;
        }
        let reserved = weights
            .schedule
            .marked_addresses()
            .position(|i| i == 99 * 4096)
            .ok_or("missing reserved mask")?;
        if direction.len() != 2248
            || direction[reserved] == F128::ZERO
            || weights.weights.len() != direction.len()
            || dot(&direction, &weights.weights) != F128::ZERO
        {
            return Err("invalid mask announcement direction".into());
        }
        #[cfg(test)]
        self.replay.check(key, weights, &direction);
        Ok(())
    }
}

impl Block {
    fn lift(self, code: &Encoder, exit: &[F128]) -> Result<Row, String> {
        let s = code.id as usize;
        let width = code.shape.width();
        let t = code.shape.queries;
        let lambda = eq_table_boolean(&self.folds);
        let inv = lambda[0].inv().ok_or("singular lane zero")?;
        let mut lanes = vec![Vec::new(); width];
        for (i, &k) in self.indices.iter().enumerate() {
            let lane = &mut lanes[k % width];
            if k % width != 0 && k / width != lane.len() {
                return Err("non-prefix mask lane".into());
            }
            lane.push(i);
        }
        let n = lanes[1..].iter().map(Vec::len).max().unwrap();
        if self.positions.len() != t
            || lanes[0].len() != exit.len()
            || n == 0
            || n > exit.len()
            || self.indices[lanes[0][n - 1]] != (n - 1) * width
            || lanes[1..].iter().any(|v| v.len() <= t)
        {
            return Err("invalid RS mask dimensions".into());
        }
        let h = interpolation(
            self.positions
                .iter()
                .map(|&x| basis(&code.domain.coords(x, 0, code.domain.tw.len()), n))
                .collect(),
        )
        .ok_or("singular opening interpolation")?;
        // For fixed exit, lane zero cancels all the other lanes weighted
        // by their fold coefficients. Reduce the side forms by this identity
        // and the t interpolation pivots in each nonzero lane.
        let d = self.forms.len();
        let reserve = usize::from(s == 2);
        let free: usize = lanes[1..].iter().map(|v| v.len() - t).sum();
        if d != [44, 106, 218][s] || free != d + reserve {
            return Err("non-square RS disclosure map".into());
        }
        let mut matrix = Vec::with_capacity(d);
        let mut rhs = Vec::with_capacity(d);
        // Visit the longest lane last so the last free variable is the
        // last odd coefficient of fold 13 (original mask address 99*4096).
        let mut order: Vec<_> = (1..width).collect();
        order.sort_by_key(|&a| lanes[a].len());
        let zero = &lanes[0];
        for form in &self.forms {
            let mut y = exit
                .iter()
                .zip(zero)
                .fold(F128::ZERO, |v, (&x, &i)| v.xor(x.mul(form[i])))
                .mul(inv);
            let mut row = Vec::with_capacity(free);
            for &a in &order {
                let scale = lambda[a].mul(inv);
                let u: Row = lanes[a]
                    .iter()
                    .zip(zero)
                    .map(|(&i, &k)| form[i].xor(scale.mul(form[k])))
                    .collect();
                for j in t..u.len() {
                    row.push(
                        h.iter()
                            .enumerate()
                            .fold(u[j], |x, (i, p)| x.xor(u[i].mul_gf64(p[j]))),
                    );
                }
            }
            if reserve == 1 {
                y = y.xor(row.pop().unwrap());
            }
            rhs.push(y);
            matrix.push(row);
        }
        // A consistent but singular square system must fail too.
        let mut solution =
            solve(matrix, rhs).ok_or_else(|| format!("non-bijective RS stage {}", s + 1))?;
        if reserve == 1 {
            solution.push(F128::ONE);
        }
        let mut word = vec![F128::ZERO; self.indices.len()];
        for (&i, &v) in zero.iter().zip(exit) {
            word[i] = v;
        }
        let mut values = solution.into_iter();
        for &a in &order {
            let lane = &lanes[a];
            for (j, &i) in lane.iter().enumerate().skip(t) {
                let x = values.next().unwrap();
                word[i] = x;
                for (p, &k) in h.iter().zip(lane) {
                    word[k] = word[k].xor(x.mul_gf64(p[j]));
                }
            }
            for (&i, &k) in lane.iter().zip(zero) {
                word[k] = word[k].xor(lambda[a].mul(word[i]));
            }
        }
        for &i in zero {
            word[i] = word[i].mul(inv);
        }
        if self.forms.iter().any(|v| dot(v, &word) != F128::ZERO) {
            return Err("RS kernel replay failed".into());
        }
        // A degree-t combination already has all t opened roots. If this
        // shortcut is inconclusive, check every leaf exactly.
        let b = lanes[order[0]].len() - t;
        let high = (t..t + b)
            .map(|j| {
                lanes[1..]
                    .iter()
                    .filter(|l| l.len() == t + b)
                    .map(|l| word[l[j]])
                    .collect()
            })
            .collect();
        if !independent(high) {
            let mut dense = vec![F128::ZERO; width * code.shape.k];
            for (&k, &x) in self.indices.iter().zip(&word) {
                dense[k] = x;
            }
            if !code.check_leaves(&dense, &self.positions) {
                return Err("stationary hidden RS leaf".into());
            }
        }
        Ok(word)
    }
}

// Require a pivot in every column, even for a consistent right-hand side.
fn solve(mut a: Vec<Row>, mut y: Row) -> Option<Row> {
    let n = a.len();
    if n == 0 || y.len() != n || a.iter().any(|v| v.len() != n) {
        return None;
    }
    for i in 0..n {
        let k = (i..n).find(|&k| a[k][i] != F128::ZERO)?;
        a.swap(i, k);
        y.swap(i, k);
        let inv = PrecompR::new(a[i][i].inv()?);
        for v in &mut a[i][i..] {
            *v = inv.mul(*v);
        }
        y[i] = inv.mul(y[i]);
        let (top, rest) = a.split_at_mut(i + 1);
        for (k, row) in rest.iter_mut().enumerate() {
            let c = PrecompR::new(row[i]);
            y[i + 1 + k] = y[i + 1 + k].xor(c.mul(y[i]));
            for (v, &u) in row[i..].iter_mut().zip(&top[i][i..]) {
                *v = v.xor(c.mul(u));
            }
        }
    }
    let mut x = vec![F128::ZERO; n];
    for i in (0..n).rev() {
        x[i] = y[i].xor(dot(&a[i], &x));
    }
    Some(x)
}

fn basis(p: &[u64], n: usize) -> Vec<u64> {
    let mut v = vec![1; n];
    for j in 1..n {
        v[j] = gf64_mul(v[j & (j - 1)], p[j.trailing_zeros() as usize]);
    }
    v
}

/// Reduce the evaluation matrix to [I | H]. All lanes and all folds
/// in one stage use the very same H. Characteristic two removes signs.
fn interpolation(mut a: Vec<Vec<u64>>) -> Option<Vec<Vec<u64>>> {
    let t = a.len();
    for j in 0..t {
        let k = (j..t).find(|&k| a[k][j] != 0)?;
        a.swap(j, k);
        let inv = gf64_inv(a[j][j])?;
        for v in &mut a[j][j..] {
            *v = gf64_mul(*v, inv);
        }
        let (left, rest) = a.split_at_mut(j);
        let (pivot, right) = rest.split_first_mut()?;
        for line in left.iter_mut().chain(right) {
            let c = line[j];
            for (x, &y) in line[j..].iter_mut().zip(&pivot[j..]) {
                *x ^= gf64_mul(c, y);
            }
        }
    }
    Some(a)
}

fn independent(mut a: Vec<Row>) -> bool {
    let columns = a.first().map_or(0, Vec::len);
    echelon(&mut a, columns)
}

/// Normalize pivots and clear the entries below them. Only the first
/// `columns` may supply pivots. Any appended right-hand side follows the
/// same operations. Return whether every equation got a pivot.
pub(super) fn echelon(a: &mut [Row], columns: usize) -> bool {
    if a.is_empty() {
        return true;
    }
    let mut i = 0;
    for j in 0..columns {
        let Some(k) = (i..a.len()).find(|&k| a[k][j] != F128::ZERO) else {
            continue;
        };
        a.swap(i, k);
        let (pivot, rest) = a[i..].split_first_mut().unwrap();
        let inv = PrecompR::new(pivot[j].inv().unwrap());
        for x in &mut pivot[j..] {
            *x = inv.mul(*x);
        }
        for line in rest {
            let c = PrecompR::new(line[j]);
            for (x, &y) in line[j..].iter_mut().zip(&pivot[j..]) {
                *x = x.xor(c.mul(y));
            }
        }
        i += 1;
        if i == a.len() {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    // Use the actual terminal-stage mask layout, with coordinate forms
    // in place of side observations so we can prescribe the kernel exactly.
    fn terminal(code: &Encoder) -> Block {
        let indices: Vec<_> = MaskSchedule::build()
            .marked_addresses()
            .filter(|k| k % 256 == 0)
            .map(|k| k / 256)
            .collect();
        let mut forms = Vec::new();
        for (i, &k) in indices.iter().enumerate() {
            if k % 32 != 0 && k / 32 >= 11 && k != 49 * 32 + 16 {
                let mut unit = vec![F128::ZERO; indices.len()];
                unit[i] = F128::ONE;
                forms.push(unit);
            }
        }
        Block {
            indices,
            forms,
            folds: vec![F128::from_gf64(7); 5],
            positions: (0..code.shape.queries).collect(),
        }
    }

    #[test]
    fn consistent_singular_map_rejects() {
        let code = Encoder::new(2, STAGES[2]);
        let mut block = terminal(&code);
        block.forms[0] = block.forms[1].clone();
        assert_eq!(
            block.lift(&code, &[F128::ZERO; 128]).unwrap_err(),
            "non-bijective RS stage 3"
        );
    }

    #[test]
    fn leaf_scan_distinguishes_two_full_rank_maps() {
        let code = Encoder::new(2, STAGES[2]);
        let mut block = terminal(&code);
        let extra = block.indices.binary_search(&(49 * 32 + 16)).unwrap();
        // Force the reserved lane to vanish at one extra point. Its
        // compensation in lane zero vanishes there as well.
        let h = interpolation(
            (0..=11)
                .map(|x| basis(&code.domain.coords(x, 0, 7), 50))
                .collect(),
        )
        .unwrap();
        let couple = |b: &mut Block, a: usize, v: F128| {
            let i = b.indices.binary_search(&(11 * 32 + a)).unwrap();
            b.forms.iter_mut().find(|f| f[i] == F128::ONE).unwrap()[extra] = v;
        };
        couple(&mut block, 16, F128::from_gf64(h[11][49]));
        let mut moving = terminal(&code);
        moving.forms.clone_from(&block.forms);
        assert_eq!(
            block.lift(&code, &[F128::ZERO; 128]).unwrap_err(),
            "stationary hidden RS leaf"
        );
        // One degree-11 lane suffices. The two-dimensional shortcut is
        // inconclusive, so the scan must accept this direction.
        couple(&mut moving, 31, F128::ONE);
        assert!(moving.lift(&code, &[F128::ZERO; 128]).is_ok());
    }
}
