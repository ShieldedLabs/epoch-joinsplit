//! Compile the three matrix sides while decoding each frame. A program fully
//! determines an ordered, duplicate-free side. Preserve the exact source for
//! other sides so the reference evaluator sees even cancelled pins.
use super::forward::ForwardSide;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, OnceLock};

/// Only inputs with repeated or out-of-order pins need the original entries.
#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub(super) struct Side {
    program: ForwardSide,
    original: Option<Matrix>,
    num_rows: usize,
    num_pins: usize,
}

impl Side {
    fn compile(matrix: Matrix) -> Self {
        let (program, canonical) = ForwardSide::compile(&matrix.offsets, &matrix.pins);
        let num_rows = matrix.offsets.len() - 1;
        let num_pins = matrix.pins.len();
        // Compare against the actual serialized entries before releasing
        // them, including in the full Recovery fixture audit.
        #[cfg(test)]
        if canonical {
            let (starts, entries) = program.restore(num_rows, num_pins);
            assert_eq!(starts, matrix.offsets);
            assert_eq!(entries, matrix.pins);
        }
        Self {
            original: (!canonical).then_some(matrix),
            program,
            num_rows,
            num_pins,
        }
    }

    fn decode(&self) -> (Vec<u32>, Vec<u32>) {
        match &self.original {
            Some(matrix) => (matrix.offsets.clone(), matrix.pins.clone()),
            None => self.program.restore(self.num_rows, self.num_pins),
        }
    }
}

#[derive(Clone, Debug)]
pub struct StoredCsr(Arc<OnceLock<Side>>);

/// The decoder is the only producer. Keep at most 32 MiB queued beyond
/// the matrices currently being processed. Under pressure it helps compile.
pub(super) struct SideJobs<'a, 's> {
    pub scope: &'a rayon::Scope<'s>,
    pub pending: &'s AtomicUsize,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub(super) struct Matrix {
    offsets: Vec<u32>,
    pins: Vec<u32>,
}

impl Matrix {
    pub(super) fn read(
        r: &mut super::circuit::Reader<'_>,
        num_rows: usize,
    ) -> Result<Self, String> {
        let n = r.vector_len()?;
        if n != num_rows.checked_add(1).ok_or("matrix size overflow")? {
            return Err("matrix offset count mismatch".into());
        }
        let mut offsets = Vec::with_capacity(n);
        r.extend_u32s(n, &mut offsets)?;
        let num_pins = r.vector_len()?;
        if offsets[0] != 0 || !offsets.is_sorted() || offsets[num_rows] as usize != num_pins {
            return Err("matrix offsets do not span its rows and pins".into());
        }
        let mut pins = Vec::with_capacity(num_pins);
        r.extend_u32s(num_pins, &mut pins)?;
        Ok(Self { offsets, pins })
    }

    /// Match every operand, in order, including unit pins and duplicates.
    /// An earlier output feeding a later form requires the sequential writer.
    pub(super) fn lookup(&self, out: u32, vals: &super::circuit::Bus) -> Option<usize> {
        let gate = |i: usize| &self.pins[self.offsets[i] as usize..self.offsets[i + 1] as usize];
        let first = (0..self.offsets.len() - 1).find(|&i| gate(i).last() == Some(&out))?;
        if vals.len() > self.offsets.len() - 1 - first {
            return None;
        }
        for (i, form) in vals.iter().enumerate() {
            let (&result, inputs) = gate(first + i).split_last()?;
            if result != out.checked_add(i as u32)?
                || inputs != &*form
                || inputs.iter().any(|&p| p >= out)
            {
                return None;
            }
        }
        Some(first)
    }
}

impl SideJobs<'_, '_> {
    pub(super) fn compile(&self, matrix: Matrix) -> StoredCsr {
        let side = Arc::<OnceLock<Side>>::default();
        let dest = Arc::clone(&side);
        let bytes = 4 * (matrix.offsets.len() + matrix.pins.len());
        let compile = move || {
            dest.set(Side::compile(matrix))
                .expect("one compiler per matrix side");
        };
        let pending = self.pending;
        if rayon::current_num_threads() == 1 || pending.load(Relaxed) + bytes > 32 << 20 {
            compile();
        } else {
            pending.fetch_add(bytes, Relaxed);
            self.scope.spawn(move |_| {
                pending.fetch_sub(bytes, Relaxed);
                compile();
            });
        }
        StoredCsr(side)
    }
}

impl StoredCsr {
    pub(super) fn from_side(side: Side) -> Self {
        Self(Arc::new(OnceLock::from(side)))
    }
    pub(super) fn compiled(&self) -> &Side {
        self.0.get().expect("compiled during load")
    }

    pub fn forward(&self) -> &ForwardSide {
        &self.compiled().program
    }

    /// The serialized offsets and pins, including repeated pins in their original order.
    pub fn decode(&self) -> (Vec<u32>, Vec<u32>) {
        self.compiled().decode()
    }
}

#[cfg(test)]
mod tests {
    use super::{Matrix, Side};
    use crate::r1cs::circuit::Bus;

    #[test]
    fn lookup_requires_the_same_forms_and_independent_outputs() {
        let mut b = Matrix {
            offsets: vec![0, 1, 5, 7],
            pins: vec![1, 0, 3, 3, 70, 68, 71],
        };
        let vals = Bus::from_parts(vec![3, 4], vec![0, 3, 3, 68]);
        assert_eq!(b.lookup(70, &vals), Some(1));
        b.pins[2] = 4;
        assert_eq!(b.lookup(70, &vals), None);
        b.pins[2] = 3;
        b.pins[6] = 72;
        assert_eq!(b.lookup(70, &vals), None);
        b.pins[6] = 71;
        b.pins[5] = 70;
        let dependent = Bus::from_parts(vec![3, 4], vec![0, 3, 3, 70]);
        assert_eq!(b.lookup(70, &dependent), None);
    }

    #[test]
    fn dense_program_restores_pins_and_trailing_empty_packet() {
        let offsets: Vec<_> = (0..=128).map(|i| 64 * i.min(64)).collect();
        let pins: Vec<_> = (1..=64).cycle().take(4096).collect();
        let side = Side::compile(Matrix {
            offsets: offsets.clone(),
            pins: pins.clone(),
        });
        assert!(side.original.is_none());
        assert_eq!(side.program.packets().next().unwrap().2.len(), 1);
        assert_eq!(side.decode(), (offsets, pins));
    }

    #[test]
    fn preserve_order_and_duplicates_even_when_they_cancel() {
        let offsets = vec![0, 6];
        let pins = vec![9, 2, 9, 0, 0, 1];
        let side = Side::compile(Matrix {
            offsets: offsets.clone(),
            pins: pins.clone(),
        });
        assert!(side.original.is_some());
        assert_eq!(side.decode(), (offsets, pins));
        for word in [0, 1, 2, 3, 256, 257] {
            let mut out = [0];
            side.program.emit(&[word], 1, &mut out);
            assert_eq!(out[0], (word ^ (word >> 1)) & 1);
        }
    }
}
