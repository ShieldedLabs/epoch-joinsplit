//! Honest-sender check. All inputs are public given the inner transcript
//! and the challenge tape. No witness, private mask or outer answer enters.
use super::{MaskSchedule, encoder::Encoder, probes::Evaluation};
use crate::{
    F128,
    field::{PrecompR, gf64_inv, gf64_mul},
};

#[cfg(feature = "rs-privacy-trial")]
mod replay;

#[cfg(feature = "rs-bijective")]
mod bijective;

type Row = Vec<F128>;

#[cfg(any(feature = "rs-privacy-trial", feature = "rs-bijective"))]
// Solve a rectangular full-rank system with unused variables set to zero.
fn solve(mut a: Vec<Row>, mut y: Row) -> Option<Row> {
    if a.is_empty() || a.len() != y.len() || a.iter().any(|v| v.len() != a[0].len()) {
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
        x[j] = y[i].xor(crate::field::dot(&a[i], &x));
    }
    Some(x)
}

/// The first n entries of the Boolean equality table in little-endian order.
fn equality(p: &[F128], n: usize) -> Row {
    let mut v = vec![F128::ZERO; n];
    v[0] = F128::ONE;
    for (bit, &a) in p.iter().enumerate() {
        let stride = 1 << bit;
        for j in 0..stride.min(n) {
            let t = v[j].mul(a);
            v[j] = v[j].xor(t);
            if j + stride < n {
                v[j + stride] = t;
            }
        }
    }
    v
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
    if a.is_empty() {
        return true;
    }
    let mut i = 0;
    for j in 0..a[0].len() {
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

#[cfg_attr(feature = "rs-privacy-trial", derive(Clone))]
struct Round {
    lanes: usize,
    count: usize,
    side: Vec<Row>,
}

impl Round {
    fn residual(&self, h: &[Vec<u64>], columns: &[usize]) -> Vec<Row> {
        let m = self.lanes;
        self.side
            .iter()
            .map(|v| {
                columns
                    .iter()
                    .map(|&j| {
                        h.iter().enumerate().fold(v[j], |x, (k, line)| {
                            x.xor(v[m * k + j % m].mul_gf64(line[j / m]))
                        })
                    })
                    .collect()
            })
            .collect()
    }

    // Exclude the last slope lane at entry. Its polynomial can then
    // equal the product of (X - x) over the queried points, leaving
    // every residual constraint unchanged after solving in other lanes.
    fn check(&self, h: &[Vec<u64>], entry: bool) -> bool {
        let m = self.lanes;
        let t = h.len();
        if self.count < (t + usize::from(entry)) * m {
            return false;
        }
        let columns: Vec<_> = (m * t..self.count)
            .filter(|j| !entry || j % m != m - 1)
            .collect();
        if columns.len() < self.side.len() {
            return false;
        }
        let full = |columns: &[usize]| independent(self.residual(h, columns));
        // The last stage has many more columns than equations. Stop on a
        // full minor, but retry all columns before declaring a deficiency.
        let trial = self.side.len() + m;
        (columns.len() >= 2 * trial && full(&columns[..trial])) || full(&columns)
    }
}

#[derive(Default)]
pub(super) struct Audit {
    #[cfg(feature = "rs-bijective")]
    bijective: Option<bijective::Check>,
    #[cfg(feature = "rs-privacy-trial")]
    replay: replay::Tape,
    rounds: Vec<Round>,
    pending: Vec<Row>,
    incoming: Vec<Vec<u64>>,
}

impl Audit {
    pub(super) fn new(_masks: &MaskSchedule) -> Self {
        Self {
            #[cfg(feature = "rs-bijective")]
            bijective: (*_masks == MaskSchedule::bijective())
                .then(|| bijective::Check::new(_masks)),
            ..Self::default()
        }
    }

    pub(super) fn finish(
        self,
        _key: &super::Key,
        _weights: &super::layout::MaskWeights,
    ) -> Result<(), String> {
        #[cfg(feature = "rs-bijective")]
        if let Some(check) = self.bijective {
            let _direction = check.verify(_key, _weights)?;
            #[cfg(all(test, feature = "rs-privacy-trial"))]
            {
                let mut word = vec![F128::ZERO; super::WORD_LEN];
                for (i, v) in _weights
                    .schedule
                    .marked_addresses()
                    .into_iter()
                    .zip(_direction)
                {
                    word[i] = v;
                }
                assert!(self.replay.forward(
                    _key,
                    _weights,
                    vec![F128::ZERO; super::WORD_LEN],
                    true,
                    word
                ));
            }
            return Ok(());
        }
        #[cfg(feature = "rs-privacy-trial")]
        return self.replay(_weights);
        #[cfg(not(feature = "rs-privacy-trial"))]
        Ok(())
    }

    pub(super) fn record(
        &mut self,
        masks: &MaskSchedule,
        q: &[F128],
        anchors: &[Evaluation],
        fresh: &[Row],
        r: F128,
        lanes: usize,
    ) -> Result<(), String> {
        #[cfg(feature = "rs-privacy-trial")]
        self.capture(q, anchors, fresh, r);
        #[cfg(feature = "rs-bijective")]
        if let Some(check) = &mut self.bijective {
            return check.record(q, anchors, fresh, r);
        }
        let depth = masks.log_word_len - q.len().ilog2() as usize;
        let count = masks
            .runs
            .iter()
            .take_while(|run| run.log_stride <= depth)
            .last()
            .map_or(0, |run| run.end >> (depth + 1));
        if r == F128::ZERO || r == F128::ONE || count == 0 {
            return Err("singular privacy fold".into());
        }
        // Holding the successor fixed, g(0) and g₂ have coefficients
        // r q_even and q_even + q_odd. Use the equivalent even/odd pair.
        let mut side = vec![
            (0..count).map(|j| q[2 * j]).collect(),
            (0..count).map(|j| q[2 * j + 1]).collect(),
        ];
        for p in self.pending.drain(..) {
            if p[0] == r {
                return Err("singular projected evaluation".into());
            }
            side.push(equality(&p[1..], count));
        }
        for a in anchors {
            side.push(equality(&a.point[1..], count));
            if lanes == 1 {
                self.pending.push(a.point[1..].to_vec());
            }
        }
        for p in fresh {
            side.push(equality(p, count));
            self.pending.push(p.clone());
        }
        // Old evaluation (1,x) on a pair is (1+x) times its successor
        // plus [r+x(1+r)] times its slope. Both siblings together give
        // one slope equation and one equation carried to the next fold.
        let mut carry = Vec::new();
        for pair in self.incoming.chunk_by(|a, b| a[1..] == b[1..]) {
            let x = pair[0][0];
            if pair.len() == 2 && x ^ pair[1][0] == 1 {
                carry.push(pair[0][1..].to_vec());
            } else if pair.len() != 1 || r == F128::ONE.xor(r).mul_gf64(x) {
                return Err("singular incoming projection".into());
            }
            side.push(
                basis(&pair[0][1..], count)
                    .into_iter()
                    .map(F128::from_gf64)
                    .collect(),
            );
        }
        self.incoming = carry;
        self.rounds.push(Round { lanes, count, side });
        Ok(())
    }

    pub(super) fn open(&mut self, code: &Encoder, positions: &[usize]) -> Result<(), String> {
        #[cfg(feature = "rs-bijective")]
        if let Some(check) = &mut self.bijective {
            #[cfg(all(test, feature = "rs-privacy-trial"))]
            self.replay.open(positions, &[]);
            return check.open(code, positions);
        }
        if !self.incoming.is_empty() {
            return Err("saturated incoming link".into());
        }
        let n = self
            .rounds
            .iter()
            .map(|b| b.count.div_ceil(b.lanes))
            .max()
            .unwrap();
        self.incoming = positions
            .iter()
            .map(|&x| code.domain.coords(x, 0, code.domain.tw.len()))
            .collect();
        let h = interpolation(self.incoming.iter().map(|x| basis(x, n)).collect())
            .ok_or("singular openings")?;
        #[cfg(feature = "rs-privacy-trial")]
        self.replay.open(positions, &self.rounds);
        for (i, b) in self.rounds.drain(..).enumerate() {
            if !b.check(&h, i == 0) {
                return Err(format!(
                    "insufficient privacy rank at stage {}, fold {i}",
                    code.id
                ));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::{Key, WORD_LEN, WORD_LOG, mask_specs};

    fn sample(i: usize) -> F128 {
        let bytes = blake3::hash(&i.to_le_bytes());
        let word = |j| u64::from_le_bytes(bytes.as_bytes()[j..j + 8].try_into().unwrap());
        F128::new(word(0), word(8))
    }

    #[test]
    fn prefixes_agree_with_sender() {
        let p: Row = (0..10).map(sample).collect();
        let coords: Vec<_> = (1..=10u64).collect();
        for n in [1, 2, 3, 17, 54, 470, 817, 1024] {
            assert_eq!(equality(&p, n), crate::eq::eq_table_boolean(&p)[..n]);
            assert_eq!(
                basis(&coords, n),
                crate::eq::monomial_weights_gf64(&coords)[..n]
            );
        }
    }

    #[test]
    fn visible_rank_does_not_imply_hidden_rank() {
        // One opening at x = 0 on each of two slope lanes.
        let h = interpolation(vec![vec![1, 0]]).unwrap();
        let first = vec![F128::ZERO, F128::ZERO, F128::ONE, F128::ZERO];
        let second = vec![F128::ZERO, F128::ZERO, F128::ZERO, F128::ONE];
        let mut b = Round {
            lanes: 2,
            count: 4,
            side: vec![first.clone()],
        };
        assert!(b.check(&h, true));
        b.side.push(second);
        assert!(b.check(&h, false));
        assert!(!b.check(&h, true));
        b.side[1] = first;
        assert!(!b.check(&h, false));
        assert!(interpolation(vec![vec![1, 0], vec![1, 0]]).is_none());
    }

    #[test]
    fn projected_pairs_and_collisions() {
        let masks = MaskSchedule::build(WORD_LOG, &mask_specs()).unwrap();
        let q = vec![F128::ZERO; WORD_LEN >> 4];
        let mut audit = Audit::default();
        let x = vec![0; 16];
        let mut y = x.clone();
        y[0] = 1;
        audit.incoming = vec![x, y];
        audit.record(&masks, &q, &[], &[], sample(5), 8).unwrap();
        assert_eq!(audit.incoming, vec![vec![0; 15]]);
        assert_eq!(audit.rounds[0].side.len(), 3);
        audit.pending.push(vec![sample(8); 16]);
        assert!(audit.record(&masks, &q, &[], &[], sample(8), 8).is_err());
        assert!(audit.record(&masks, &q, &[], &[], F128::ZERO, 8).is_err());
    }

    // Synthetic public tapes isolate the cost of the check. The actual
    // proof vector test uses the running claim and all sampled positions.
    #[test]
    fn thirteen_folds() {
        let masks = MaskSchedule::build(WORD_LOG, &mask_specs()).unwrap();
        let key = Key::new(&[], &masks).unwrap();
        let mut q = vec![F128::ZERO; WORD_LEN];
        for (j, value) in q[..2048].iter_mut().enumerate() {
            *value = sample(j);
        }
        let mut elapsed = Vec::new();
        for seed in 1..=16 {
            let mut n = seed * 10000;
            let mut point = |len| {
                (0..len)
                    .map(|_| {
                        n += 1;
                        sample(n)
                    })
                    .collect::<Row>()
            };
            let mut audit = Audit::default();
            let mut size = 128;
            let mut cost = std::time::Duration::ZERO;
            for code in &key.encoders {
                let s = code.shape;
                let mut anchors: Vec<_> = (0..s.anchors)
                    .map(|_| Evaluation {
                        point: point(s.dim()),
                        value: F128::ZERO,
                    })
                    .collect();
                for (i, &z) in s.fresh.iter().enumerate() {
                    let fresh: Vec<_> = (0..z).map(|_| point(s.dim() - 1 - i)).collect();
                    let r = point(1)[0];
                    let now = std::time::Instant::now();
                    audit
                        .record(
                            &masks,
                            &q[..1 << (s.dim() - i)],
                            &anchors,
                            &fresh,
                            r,
                            s.width() >> (i + 1),
                        )
                        .unwrap();
                    cost += now.elapsed();
                    for a in &mut anchors {
                        a.point.remove(0);
                    }
                }
                let mut pos: Vec<_> = (0..s.queries)
                    .map(|j| (j * 31847 + seed * 193 + 223) % s.n())
                    .collect();
                pos.sort_unstable();
                size += audit
                    .rounds
                    .iter()
                    .map(|b| b.lanes * pos.len() + b.side.len())
                    .sum::<usize>();
                let now = std::time::Instant::now();
                audit.open(code, &pos).unwrap();
                cost += now.elapsed();
            }
            assert_eq!(size, 2247);
            elapsed.push(cost);
        }
        elapsed.sort();
        eprintln!(
            "Median rank check over 16 synthetic tapes: {:?}",
            elapsed[8]
        );
    }
}
