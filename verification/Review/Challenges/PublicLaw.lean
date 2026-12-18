import Review.Challenges.FieldGame
import Review.Challenges.RecoveryDraw

/-! The outer comparison with an equation chosen at entry. All the prover's structured
messages can be reconstructed from a field disclosure and the caches,
with no hypothesis on the rank or release tests of the privacy model. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
open Commitment

variable (parent : Privacy.Trees.Parent) (bridge : Bridge) (w : Composition.Word)
  (ids : Trials) (publicInput : Security.Public) (id : Digest) (l : Online.Log)
  (observe : Outcome → Algo Online.Oracle Bool)

theorem publicLaw :
    (𝔼 m, 𝔼 α, seen (prove ids w (fun a p => mixed m α w (bridge a p)) publicInput id) l
      (fun h y => (observe y).expect h fun _ yes => if yes then 1 else 0)) =
    𝔼 s, 𝔼 y, 𝔼 z, fieldGame ((controls parent s).sender y) z w ids publicInput id l observe bridge := by
  rw [tapeLaw parent w ids bridge publicInput id l _ _ (fun _ _ _ _ => rfl)]
  apply expect_congr rfl
  intro s _
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro z _
  rw [fieldLaw, (recover y z).1, (recover y z).2]

/-- Use the compiled Recovery claim. The inner response may depend
on the stamp, the entry evaluations and the prover's private coins.
The bridge itself is still supplied as a function. -/
theorem recoveryFieldBound {A M : Type} [Fintype M] [Nonempty M]
    (L : Composition.Layout) (I : Composition.Circuit)
    (start : Algo Online.Oracle A) (statement : A → Security.Public)
    (word : A → M → Composition.Word) (msg : A → M → Message)
    (after : A → Digest → Option Outcome → Algo Online.Oracle Bool) :
    let word' := fun a (r : M × Masks × F) => word a r.1
    let claim := fun a (r : M × Masks × F) =>
      compiled L I (word' a r) r.2.1 r.2.2 (msg a r.1)
    |realView start statement word' claim after -
      (start.expect [] fun h a => 𝔼 r, 𝔼 id, 𝔼 s, 𝔼 y, 𝔼 z,
        fieldGame ((controls parent s).sender y) z (word a r) full (statement a) id h
          (fun p => after a id (some p)) (equation L I (msg a r)))| ≤
      255 / 2^128 + (Reference.maxCalls start : ℝ) / 2^256 := by
  intro word' claim
  refine le_trans (le_of_eq ?_)
    (recoveryTapeBound L I start statement word msg after parent)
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
  symm
  rw [fieldLaw, (recover y z).1, (recover y z).2]

end Review.Fields
