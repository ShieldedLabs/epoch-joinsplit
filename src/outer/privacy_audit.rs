//! Development only. Freeze public coins, run the actual sender, solve for
//! compensating masks, then run the sender again with the recovered masks.
//! This samples the linear image condition. It does not certify other tapes.
use super::{
    Encoder, Exchange, Key, LinearClaim, MaskSchedule, STAGES, Stage, TERMINAL, WORD_LEN,
    probes::Evaluation,
};
use crate::{
    F128 as F,
    blinding::BlindingStream,
    eq::{eq_table_boolean, monomial_weights_gf64},
    field::{PrecompR, dot},
    phase_buffer::PhaseBuffer,
    transcript::ChainedChannel,
};

const Z: F = F::ZERO;
const O: F = F::ONE;
type Samples = [Vec<usize>; 3];
type Word = PhaseBuffer<F>;

// Four simultaneous right sides: one difference and three ways of
// changing the hidden leaves.
struct System {
    // A unit mask stays supported at one address through every fold.
    z: F,
    active: Vec<(usize, F)>,
    entry: Vec<(usize, F)>,
    equations: Vec<Vec<F>>,
}

fn lanes(s: Stage) -> [usize; 3] {
    [5, 3, 1].map(|i| s.width() - i)
}

impl System {
    fn new(schedule: &MaskSchedule, z: F) -> Self {
        let active = schedule.marked_addresses().map(|i| (i, O)).collect();
        Self {
            z,
            active,
            entry: vec![],
            equations: vec![],
        }
    }

    fn equation(&mut self, f: impl Fn(usize) -> F, rhs: F) -> &mut [F] {
        let mut row: Vec<_> = self.active.iter().map(|&(i, a)| a.mul(f(i))).collect();
        row.extend([rhs, Z, Z, Z]);
        self.equations.push(row);
        &mut self.equations.last_mut().unwrap()[self.active.len()..]
    }

    fn enter(&mut self, code: &Encoder, anchors: &[Evaluation]) {
        self.entry.clone_from(&self.active);
        let s = code.shape;
        for (j, lane) in lanes(s).into_iter().enumerate() {
            // These are degree-ordered RS basis coefficients. Normalize the
            // degree-t coefficient to one, clearing everything above it.
            let end = s.queries + [9, 27, 6][code.id as usize];
            assert!(
                self.active
                    .iter()
                    .all(|&(i, _)| i % s.width() != lane || i / s.width() < end)
            );
            for d in s.queries..end {
                let rhs = self.equation(|i| if i == d * s.width() + lane { O } else { Z }, Z);
                if d == s.queries {
                    rhs[1 + j] = O;
                }
            }
        }
        for a in anchors {
            let w = eq_table_boolean(&a.point);
            self.equation(|i| w[i], a.value);
        }
    }

    fn fold(&mut self, q: &[F], anchors: &[Evaluation], fresh: &[Vec<F>], sent: &[F], r: F) {
        let mut y = sent.iter().copied();
        self.equation(|i| if i % 2 == 0 { q[i] } else { Z }, y.next().unwrap());
        self.equation(|i| q[i].xor(q[i ^ 1]), y.next().unwrap());
        for a in anchors {
            let w = eq_table_boolean(&a.point[1..]);
            self.equation(|i| w[i / 2], y.next().unwrap());
        }
        for point in fresh {
            let w = eq_table_boolean(point);
            for bit in 0..2 {
                self.equation(
                    |i| if i % 2 == bit { w[i / 2] } else { Z },
                    y.next().unwrap(),
                );
            }
        }
        assert!(y.next().is_none());
        for (i, a) in &mut self.active {
            *a = a.mul(if *i % 2 == 0 { O.xor(r) } else { r });
            *i /= 2;
        }
    }

    fn open(&mut self, code: &Encoder, xs: &[usize], leaves: &[F]) {
        // Use full opened leaves, including lane zero. Folded links and
        // all transmitted fields are compared separately on dense replay.
        std::mem::swap(&mut self.active, &mut self.entry);
        let width = code.shape.width();
        for (&x, leaf) in xs.iter().zip(leaves.chunks_exact(width)) {
            let w = monomial_weights_gf64(&code.domain.coords(x, 0, code.domain.tw.len()));
            let mut coefficients: Vec<_> = w.into_iter().map(F::from_gf64).collect();
            for (j, src) in code.taps() {
                coefficients[src] = coefficients[src].xor(self.z.mul(coefficients[j]));
            }
            for (lane, &y) in leaf.iter().enumerate() {
                self.equation(
                    |i| {
                        if i % width == lane {
                            coefficients[i / width]
                        } else {
                            Z
                        }
                    },
                    y,
                );
            }
        }
        std::mem::swap(&mut self.active, &mut self.entry);
    }

    // Sparse equations first. Dependent equations must have zero residual
    // on every legitimate right side. Free variables are set to zero.
    fn solve(mut self) -> [Vec<F>; 4] {
        let n = self.active.len();
        self.equations
            .sort_by_cached_key(|row| row[..n].iter().filter(|&&a| a != Z).count());
        let mut pivots: Vec<Option<Vec<F>>> = vec![None; n];
        'row: for mut row in self.equations {
            for j in 0..n {
                if row[j] == Z {
                    continue;
                }
                if let Some(p) = &pivots[j] {
                    let a = PrecompR::new(row[j]);
                    for (x, &b) in row[j..].iter_mut().zip(&p[j..]) {
                        *x = x.xor(a.mul(b));
                    }
                } else {
                    let a = PrecompR::new(row[j].inv().unwrap());
                    for x in &mut row[j..] {
                        *x = a.mul(*x);
                    }
                    pivots[j] = Some(row);
                    continue 'row;
                }
            }
            assert_eq!(&row[n..n + 4], &[Z; 4], "inconsistent mask equations");
        }
        let rank = pivots.iter().flatten().count();
        eprintln!("rank {rank} with {n} masks (including 126 reserve constraints)");
        assert_eq!(rank, 2247 + 126);
        std::array::from_fn(|k| {
            let mut x = vec![Z; n];
            for (i, p) in pivots.iter().enumerate().rev() {
                if let Some(row) = p {
                    x[i] = row[n + k].xor(dot(&x[i + 1..], &row[i + 1..n]));
                }
            }
            x
        })
    }
}

// Exchange uses draws without grinding or absorbing messages in this mode.
// Only the first run constructs the matrix. Replays use no matrix arithmetic.
pub(crate) struct Trace {
    pub(super) fields: Vec<F>,
    reconstructed: Vec<F>,
    folds: Vec<F>,
    samples: Samples,
    singular: bool,
    system: Option<System>,
}

impl Trace {
    pub(super) fn positions(&self, s: Stage) -> Vec<usize> {
        self.samples[STAGES.iter().position(|&stage| stage == s).unwrap()].clone()
    }

    pub(super) fn fold(
        &mut self,
        code: &Encoder,
        q: &[F],
        anchors: &[Evaluation],
        fresh: &[Vec<F>],
        r: F,
    ) {
        self.folds.push(r);
        let Some(sys) = &mut self.system else { return };
        if q.len() == code.shape.k * code.shape.width() {
            sys.enter(code, anchors);
        }
        let start = self.fields.len() - 2 - anchors.len() - 2 * fresh.len();
        sys.fold(q, anchors, fresh, &self.fields[start..], r);
    }

    // Make the first two final probes proportional on the omitted head
    // while keeping their full evaluations distinct. Bits 5 and 6 are
    // zero at every index below 32.
    pub(super) fn adjust_points(&self, points: &mut [Vec<F>], dim: usize) {
        if self.singular && dim == 7 {
            let (first, rest) = points.split_first_mut().unwrap();
            // A low coordinate of one must pass the suffix check.
            first[0] = F::ONE;
            rest[0][..5].copy_from_slice(&first[..5]);
            assert_ne!(first[5], rest[0][5]);
        }
    }

    pub(super) fn terminal(&mut self, eqs: &[Evaluation], h: &[F]) {
        if self.singular {
            assert_eq!(
                super::terminal::reconstruct(eqs, &h[eqs.len()..]),
                Err("singular terminal OOD system")
            );
        }
        self.reconstructed.extend_from_slice(h);
        let Some(sys) = &mut self.system else { return };
        for (i, &y) in h.iter().enumerate() {
            sys.equation(|j| if i == j { O } else { Z }, y);
        }
    }

    pub(super) fn open(&mut self, code: &Encoder, leaves: &[F]) {
        self.reconstructed.extend_from_slice(leaves);
        let Some(sys) = &mut self.system else { return };
        sys.open(code, &self.samples[code.id as usize], leaves);
    }
}

// The three recovered directions must induce an invertible diagonal
// submatrix at every unopened address, in all three actual encodings.
fn check_leaves(
    key: &Key<'_>,
    samples: &Samples,
    mut word: Word,
    direction: usize,
    folds: &[F],
    z: F,
) {
    let mut k = 0;
    for (code, xs) in key.encoders.iter().zip(samples) {
        let mut opened = xs.iter().copied().peekable();
        code.shear(&mut word, z);
        code.visit_leaves(&word, |pos, leaf| {
            if opened.next_if_eq(&pos).is_some() {
                assert!(leaf.iter().all(|&v| v == Z));
            } else {
                for (j, lane) in lanes(code.shape).into_iter().enumerate() {
                    assert_eq!(
                        leaf[lane] != Z,
                        j == direction,
                        "stage {}, address {pos}, lane {lane}",
                        code.id
                    );
                }
            }
        });
        code.shear(&mut word, z);
        assert!(opened.next().is_none());
        for _ in code.shape.fresh {
            super::fold(&mut word, folds[k]);
            k += 1;
        }
    }
    assert_eq!(k, folds.len());
}

fn trial(key: &Key<'_>, seed: [u8; 32], clustered: bool, singular: bool) {
    let stream = |label| BlindingStream::outer(&blake3::derive_key(label, &seed));
    let mut public = stream("outer audit public");
    let z = public.next_field();
    // Stress both transitions with the most tightly paired samples,
    // including zero at every stage. Never resample after seeing a tape.
    let samples: Samples = std::array::from_fn(|i| {
        let s = STAGES[i];
        if clustered {
            return (0..s.queries).collect();
        }
        let mut xs = std::collections::BTreeSet::new();
        while xs.len() < s.queries {
            xs.insert(public.next_field().lo() as usize % s.n());
        }
        xs.into_iter().collect()
    });
    let q = crate::composition::RecoveryCircuit::audit_claim(&blake3::derive_key(
        "outer audit fixture",
        &seed,
    ))
    .unwrap();
    let pivot = q
        .iter()
        .position(|&a| a != Z)
        .expect("nonzero Recovery claim");

    let run = |word: Word, system| {
        let mut io = Exchange {
            channel: ChainedChannel::new(blake3::derive_key("outer audit coins", &seed)),
            wire: vec![],
            audit: Some(Trace {
                fields: vec![],
                reconstructed: vec![],
                folds: vec![],
                samples: samples.clone(),
                singular,
                system,
            }),
        };
        key.execute(&mut io, word, z, |_, _| {
            Ok(LinearClaim {
                q: q.to_vec().into(),
                target: Z,
            })
        })
        .unwrap();
        let t = io.audit.unwrap();
        assert_eq!(t.fields.len(), 2248);
        assert_eq!(t.reconstructed.len(), 1856 + TERMINAL);
        t
    };

    let mut private = stream("outer audit difference");
    let mut delta = Word::zeroed_field(WORD_LEN);
    for a in &mut delta[..] {
        *a = private.next_field();
    }
    delta[pivot] = delta[pivot].xor(dot(&delta, &q).mul(q[pivot].inv().unwrap()));
    assert_eq!(dot(&delta, &q), Z);
    let mut target = run(delta, Some(System::new(key.masks, z)));
    let solutions = target.system.take().unwrap().solve();
    for (i, x) in solutions.into_iter().enumerate() {
        let mut word = Word::zeroed_field(WORD_LEN);
        for (addr, a) in key.masks.marked_addresses().zip(x) {
            word[addr] = a;
        }
        if i == 0 {
            let mut damaged = Word::from(word.to_vec());
            let slot = key.masks.marked_addresses().next().unwrap();
            damaged[slot] = damaged[slot].xor(O);
            assert_ne!(
                run(damaged, None).fields,
                target.fields,
                "changed mask escaped replay"
            );
        } else {
            check_leaves(key, &samples, word.to_vec().into(), i - 1, &target.folds, z);
        }
        let actual = run(word, None);
        assert_eq!(actual.folds, target.folds);
        for (j, (&a, &b)) in actual
            .fields
            .iter()
            .chain(&actual.reconstructed)
            .zip(target.fields.iter().chain(&target.reconstructed))
            .enumerate()
        {
            assert_eq!(
                a,
                if i == 0 { b } else { Z },
                "solution {i}, observation {j}"
            );
        }
    }
    eprintln!(
        "clustered={clustered}, singular={singular}: all fields replayed and all three leaf directions checked"
    );
}

#[test]
#[ignore = "development-only full outer image audit"]
fn containment() {
    let seed = std::env::var("JOINSPLIT_AUDIT_SEED")
        .map(|s| blake3::Hash::from_hex(s).unwrap())
        .unwrap_or_else(|_| {
            let mut bytes = [0; 32];
            getrandom::fill(&mut bytes).unwrap();
            blake3::Hash::from(bytes)
        });
    eprintln!("JOINSPLIT_AUDIT_SEED={seed}");
    let masks = MaskSchedule::build();
    let key = Key::new(&masks);
    trial(
        &key,
        blake3::derive_key("random positions", seed.as_bytes()),
        false,
        false,
    );
    trial(
        &key,
        blake3::derive_key("forced clustered", seed.as_bytes()),
        true,
        false,
    );
    trial(
        &key,
        blake3::derive_key("singular terminal", seed.as_bytes()),
        true,
        true,
    );
}
