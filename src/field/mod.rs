//! `Monbijou` binary field tower (`GF(2^8) ⊂ GF(2^64) ⊂ GF(2^128)`) and `F_2`-linear/Galois helpers.

pub mod gf128;
pub mod gf8;
pub mod linear;

pub(crate) use gf128::dot;
pub use gf128::{
    F128, Gf64Reducer, MONBIJOU_POLY, PrecompGf64, PrecompR, UnredAcc, UnredGf64, clmul64,
    gf64_inv, gf64_mul, gf64_pow, reduce_monbijou_u128,
};
#[cfg(target_arch = "aarch64")]
pub use linear::transpose_128x128;
pub use linear::{
    GaloisTables, apply_byte_table, apply_u64_byte_table, build_byte_table, build_u64_byte_table,
    fill_byte_table, fill_u64_byte_table,
};
