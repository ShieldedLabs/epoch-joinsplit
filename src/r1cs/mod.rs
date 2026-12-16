//! Packed binary constraints, copy ports and witness generation for IWK1 circuits.
pub mod blake2;
mod bus;
pub mod circuit;
pub(crate) mod copy_walk;
pub mod forward;
mod limbs;
mod sliced;
pub mod stored_matrix;
pub mod witness;

pub use circuit::{CircuitLayout, KernelCircuit};
pub use copy_walk::{ColumnUses, CopyColumn};
pub use witness::{WitnessGenerator, WitnessView, pack_witness_f128};
