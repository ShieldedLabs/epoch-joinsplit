import Boundary.Fit
import Review.Proof.System

/-! Load the same checked system for both review scopes. -/
noncomputable section
namespace Review
open Ironwood Boundary
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500

/-- The algorithm audit adds just the equality with the high-level verifier. -/
def loadVerifier : IO {sys : System Online.Oracle Reference.Proof //
    sys.Secure Online.raw ∧ sys.verify = verify sys.key} := do
  let ⟨layout, cert⟩ ← checkedDimensions
  let some ⟨p, covers⟩ := Placement.fit? layout.circuit
    | throw (IO.userError "no checked covering placement for the Recovery circuit")
  return ⟨recovery cert.dimensions p,recovery_secure p cert covers,rfl⟩

/-- Keep the same checked pair and all its security guarantees. -/
def loadSystem : IO {sys : System Online.Oracle Reference.Proof // sys.Secure Online.raw} := do
  let s ← loadVerifier
  return ⟨s.val,s.property.1⟩

end Review
