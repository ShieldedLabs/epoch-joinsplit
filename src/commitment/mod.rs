//! Merkle commitments over Reed–Solomon evaluations.
pub mod merkle;
pub use merkle::{Blake3Merkle, MerkleHasher, verify_multiproof};
