use super::{Key, MaskSchedule, STAGES, layout::MaskWeights, probes::Evaluation, rank::Audit};
use crate::F128;
// SplitMix64 only chooses reproducible test inputs.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
    fn field(&mut self) -> F128 {
        F128::new(self.next(), self.next())
    }
    fn point(&mut self, n: usize) -> Vec<F128> {
        (0..n).map(|_| self.field()).collect()
    }
}

// Keep the homogeneous weight part. The prover supplies no witness here.
fn check(key: &Key, pos: &[Vec<usize>; 3], rng: &mut Rng) -> Result<(), String> {
    let schedule = key.masks;
    let weights = MaskWeights {
        schedule,
        weights: rng.point(schedule.total_masks),
    };
    let mut q = vec![F128::ZERO; schedule.word_len()];
    let mut ids: Vec<_> = schedule.marked_addresses().collect();
    for (&i, &v) in ids.iter().zip(&weights.weights) {
        q[i] = v
    }
    let mut a = Audit::new(schedule);
    for (s, shape) in STAGES.iter().enumerate() {
        let mut anchors: Vec<_> = (0..shape.anchors)
            .map(|_| Evaluation {
                point: rng.point(shape.dim()),
                value: F128::ZERO,
            })
            .collect();
        for &f in shape.fresh {
            let fresh: Vec<_> = (0..f)
                .map(|_| rng.point(q.len().ilog2() as usize - 1))
                .collect();
            let r = rng.field();
            a.record(&q, &anchors, &fresh, r)?;
            for p in &mut anchors {
                p.point.remove(0);
            }
            for i in &mut ids {
                *i /= 2;
            }
            ids.dedup();
            let mut out = vec![F128::ZERO; q.len() / 2];
            for &i in &ids {
                out[i] = q[2 * i].xor(r.mul(q[2 * i].xor(q[2 * i + 1])));
            }
            q = out;
        }
        a.open(&key.encoders[s], &pos[s])?;
    }
    a.finish(key, &weights)
}

// Only the candidate filter uses this predicate. All controls still go through Audit.
fn eligible(s: usize, v: &[usize]) -> bool {
    let w = [16, 32, 1][s];
    (s == 0 || v[0] >= 2 && v.windows(2).all(|p| p[0] >= 64 || p[0] / 2 != p[1] / 2))
        && v.windows(2).filter(|p| p[0] / w == p[1] / w).count() <= 3
}

// 0 random, 1-8 low collisions and dense groups, 9-14 structured,
// 15-18 paired controls across the threshold, 19-20 three aligned pairs.
pub fn run() {
    let masks = MaskSchedule::build();
    let key = Key::new(&[], &masks).unwrap();
    let mut rng = Rng(999);
    for case in 0..21 {
        let mut failures = 0;
        let mut err = String::new();
        let times = if case == 0 {
            512
        } else if case < 9 {
            4
        } else {
            32
        };
        for trial in 0..times {
            let mut pos: [Vec<usize>; 3] = Default::default();
            if case >= 15 {
                let s = (case - 15) / 2 % 2;
                let pairs = if case < 19 { 8 + s + (case % 2) } else { 3 };
                for i in 0..pairs {
                    let x = (16 << s) * (1000 + 73 * i) + 2 * (trial % 8);
                    pos[s].extend([x, x + 1])
                }
            }
            if case > 0 && case < 9 {
                let s = (case - 1) % 2;
                let w = STAGES[s + 1].width();
                match (case - 1) / 2 {
                    0 => {
                        pos[s].push(w + 3);
                        pos[s + 1].push(1)
                    }
                    1 => {
                        pos[s].push(2 * w + 3);
                        pos[s + 1].extend([2, 3])
                    }
                    2 => {
                        pos[s].extend((2 * w..4 * w).step_by(2));
                        pos[s + 1].push(2)
                    }
                    _ => pos[s].extend(137 * w..138 * w),
                }
            }
            for (s, v) in pos.iter_mut().enumerate() {
                let shape = STAGES[s];
                let w = [16, 32, 2][s];
                let mut j = 0;
                while v.len() < shape.queries {
                    let x = match case {
                        9 => w * (j + 1) + (trial % w),
                        10 => w * (1 << (trial % 6)) * (j + 1) + (trial % w),
                        11 => 2 * j + (trial % 2),
                        12 => 2 * j + (rng.next() as usize % 2),
                        13 if s == 0 => 16 * (j + 8) + (j % 5 + trial) % 16,
                        13 if s == 1 && j < 4 => 8 + 2 * j + trial % 2,
                        14 if s == 1 => 32 * (j + 2) + (j % 5 + trial) % 32,
                        14 if s == 2 && j == 0 => 2 + trial % 2,
                        14 if s == 2 && j == 1 => 4 + trial % 2,
                        _ => (rng.next() as usize) % shape.n(),
                    };
                    j += 1;
                    if !v.contains(&x) {
                        v.push(x);
                        v.sort();
                        if (case == 0 || (9..15).contains(&case) || case >= 19) && !eligible(s, v) {
                            v.retain(|&y| y != x);
                        }
                    }
                }
            }
            let excluded = (1..9).contains(&case) || (15..19).contains(&case);
            assert_eq!(
                excluded,
                pos.iter().enumerate().any(|(s, v)| !eligible(s, v))
            );
            if let Err(e) = check(&key, &pos, &mut rng) {
                err = e;
                failures += 1
            }
        }
        println!("case {case} failed {failures}/{times} {err}");
        let singular = (1..9).contains(&case) || matches!(case, 15 | 17);
        assert_eq!(failures, if singular { times } else { 0 });
        if singular {
            assert_eq!(
                err,
                format!(
                    "non-bijective RS stage {}",
                    2 + (case == 17 || case % 2 == 0) as usize
                )
            );
        }
    }
}
