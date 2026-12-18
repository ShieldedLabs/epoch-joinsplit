//! Pack the Lean export into the pinned runtime image for `./check prepare`.
use epoch_joinsplit::r1cs::KernelCircuit;

fn main() -> Result<(), String> {
    let bytes = KernelCircuit::load("circuits/recovery.iwk")?.pack_recovery()?;
    println!("{} {}", bytes.len(), blake3::hash(&bytes));
    std::fs::write("circuits/recovery.bin", bytes).map_err(|e| e.to_string())
}
