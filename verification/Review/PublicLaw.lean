import Review.FieldGame
import Review.RecoveryDraw

/-! The fixed-claim outer comparison. All the prover's structured
messages can be reconstructed from a field disclosure and the caches,
with no hypothesis on the rank or release tests of the privacy model. -/
noncomputable section
namespace Review.Fields
open DriftLab Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
open Commitment

variable (parent : Privacy.Trees.Parent) (c : Concrete.Claim) (w : Composition.Word)
  (ids : Trials) (publicInput : Security.Public) (id : Digest) (l : Online.Log)
  (observe : Outcome → Algo Online.Oracle Bool)

theorem publicLaw :
    (𝔼 m, 𝔼 α, seen (prove ids w (fun _ _ => mixed m α w c) publicInput id) l
      (fun h y => (observe y).expect h fun _ yes => if yes then 1 else 0)) =
    𝔼 s, 𝔼 y, 𝔼 z, fieldGame ((controls parent s).sender y) c z w ids publicInput id l observe := by
  rw [tapeLaw parent w ids (fun _ _ => c) publicInput id l _ _ (fun _ _ _ _ => rfl)]
  apply expect_congr rfl
  intro s _
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro z _
  rw [fieldLaw, (recover y z).1, (recover y z).2]

/-- For an inner response fixed before this attempt, compare the
actual typed outer sender with the public replay on real commitments.
The response may depend on earlier observations and prover coins. -/
theorem recoveryFieldBound {A M : Type} [Fintype M] [Nonempty M]
    (L : Composition.Layout) (I : Composition.Circuit)
    (start : Algo Online.Oracle A) (statement : A → Security.Public)
    (word : A → M → Composition.Word) (msg : A → M → Composition.Response × F × F)
    (after : A → Digest → Option Outcome → Algo Online.Oracle Bool) :
    let word' := fun a (r : M × Masks × F) => word a r.1
    let claim := fun a (r : M × Masks × F) =>
      compiled L I (word' a r) r.2.1 r.2.2 (fun _ _ => msg a r.1)
    |realView start statement word' claim after -
      (start.expect [] fun h a => 𝔼 r, 𝔼 id, 𝔼 s, 𝔼 y, 𝔼 z,
        fieldGame ((controls parent s).sender y)
          (let (v,b,d) := msg a r
           let f := L.mixed I v b d
           ⟨Equation.dot f.coeff,f.offset⟩)
          z (word a r) full (statement a) id h (fun p => after a id (some p)))| ≤
      255 / 2^128 + (Reference.maxCalls start : ℝ) / 2^256 := by
  intro word' claim
  refine le_trans (le_of_eq ?_)
    (recoveryTapeBound L I start statement word (fun a r _ _ => msg a r) after parent)
  apply congrArg abs
  apply congrArg
  apply congrArg
  funext h a
  apply expect_congr rfl
  intro r _
  apply expect_congr rfl
  intro id _
  apply expect_congr rfl
  intro s _
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro z _
  let (v,b,d) := msg a r
  let f := L.mixed I v b d
  let c : Concrete.Claim := ⟨Equation.dot f.coeff,f.offset⟩
  symm
  erw [fieldLaw c (word a r) full (statement a) id h (fun p => after a id (some p))
    (controls parent s) _ _ (stages y z), (recover y z).1, (recover y z).2]

end Review.Fields
