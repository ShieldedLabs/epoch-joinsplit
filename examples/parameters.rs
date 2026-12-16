//! Generate the public constants consumed by the Lean exporter. Each record is a
//! canonical 32-byte little-endian integer. No transaction data enter the tables.
use ff::{Field, PrimeField};
use group::{Curve, Group};
use halo2_poseidon::{P128Pow5T3, Spec};
use pasta_curves::{
    arithmetic::{CurveAffine, CurveExt},
    pallas::{Base, Point},
};

pub const IVK: &str = "z.cash:Orchard-CommitIvk";
pub const NOTE: &str = "z.cash:Orchard-NoteCommit";

pub fn coords(p: Point) -> (Base, Base) {
    let affine = p.to_affine();
    let c = affine.coordinates();
    if bool::from(c.is_some()) {
        let c = c.unwrap();
        (*c.x(), *c.y())
    } else {
        (Base::ZERO, Base::ZERO)
    }
}

pub fn generator(label: &[u8]) -> Point {
    Point::hash_to_curve("z.cash:Orchard")(label)
}

pub fn write(path: &str, window_bits: usize) -> std::io::Result<()> {
    assert!(matches!(window_bits, 4 | 8));
    let mut data = Vec::new();
    let mut field = |x: Base| data.extend(x.to_repr());
    for (x, y) in sinsemilla::SINSEMILLA_S {
        field(x);
        field(y);
    }
    for domain in [IVK, NOTE] {
        let (x, y) = coords(Point::hash_to_curve(sinsemilla::Q_PERSONALIZATION)(
            format!("{domain}-M").as_bytes(),
        ));
        field(x);
        field(y);
    }
    for mut base in [
        generator(b"G"),
        Point::hash_to_curve(&format!("{IVK}-r"))(&[]),
        Point::hash_to_curve(&format!("{NOTE}-r"))(&[]),
        generator(b"K"),
    ] {
        for offset in (0..255).step_by(window_bits) {
            let mut p = Point::identity();
            for _ in 0..(1 << window_bits.min(255 - offset)) {
                let (x, y) = coords(p);
                field(x);
                field(y);
                field(x.square());
                p += base;
            }
            for _ in 0..window_bits {
                base = base.double();
            }
        }
    }
    let (constants, matrix, _) = <P128Pow5T3 as Spec<Base, 3, 2>>::constants();
    for c in constants
        .into_iter()
        .flatten()
        .chain(matrix.into_iter().flatten())
    {
        field(c);
    }
    std::fs::write(path, data)
}

fn main() -> std::io::Result<()> {
    std::fs::create_dir_all("circuits")?;
    write("circuits/joinsplit-parameters-8.bin", 8)
}
