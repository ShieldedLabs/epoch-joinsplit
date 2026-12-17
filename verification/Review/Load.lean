import Proofs.Recovery.Check
import Review.Proof.Verifier

/-! This binds the independent certificate checker to the security theorem.
The IO boundary stays explicit. Lean proves the postcondition on a returned
value. The native checker compares the actual file and can fail. -/
noncomputable def Review.load : IO {k : Review.Key // Review.Secure k} := do
  let ⟨_,kernel⟩ ← checkedDimensions
  return Review.certify kernel
