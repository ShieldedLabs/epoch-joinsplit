import Review.Rank.Centered

/-! With fixed public inputs and witness, the observer may retain any
state across the commitment. Its first phase has no input from the
sender. Interchanging their calls preserves the entire observation. -/
noncomputable section
namespace Review.Fields.Guard
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 650000
open Composition
attribute [local irreducible] Finset.expect

variable {A : Type} (w : Word) (x : Security.Public) (L : Layout) (I : Circuit)
  (reply : Response × F × F) (start : Algo Online.Oracle A)
  (after : A → Digest → Option Outcome → Algo Online.Oracle Bool)

private theorem delay :
    session w x L I reply start (fun a => guarded (after a)) =
      attempt w x (guarded (fun id out => start.bind fun a => after a id out)) L I reply := by
  unfold attempt session realView
  dsimp only
  rw [Algo.expect,← OuterProof.commute]
  apply expect_congr rfl
  intro r _
  rw [← OuterProof.commute]
  apply expect_congr rfl
  intro id _
  let word := w + scatter r.1
  let claim := compiled L I word r.2.1 r.2.2 (fun _ _ => reply)
  have h := exchangeQueries (prove full word claim x id).run [] start
    (fun a p => guarded (after a) id p) (fun yes => if yes then 1 else 0)
  simp only [Algo.expect_bind,guarded] at h ⊢
  exact h

theorem adaptive
    (cap : ∀ id out, Reference.maxCalls (start.bind fun a => after a id out) ≤ 2^63)
    (ok : ∀ m, (publicClaim L I reply).claim.holds (w + scatter m)) :
    |session w x L I reply start (fun a => guarded (after a)) -
      session (publicClaim L I reply).dummy x L I reply start (fun a => guarded (after a))| ≤
      7560 / 2^128 := by
  rw [delay,delay]
  exact privacy _ _ _ cap _ _ _ ok

end Review.Fields.Guard
