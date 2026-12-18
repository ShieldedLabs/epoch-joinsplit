import Review.Outer.Observer
import Review.Sender.RecoveryComplete

/-! Switch only the sender's structured challenges to independent draws.
Prior calls can determine the statement, witness and placement. Both
games include refusals, keep cached compression and expose the proof
to the same observer on the populated oracle. Both still use the witness. -/
noncomputable section
namespace Review.RecoveryObserver
open Drift Ironwood Boundary Privacy.RS Privacy.RS.Concrete OuterProof
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
attribute [local irreducible] InnerSender.send Attempt.prove

variable {C : R1CS.ChipCircuit} (dims : Dimensions C) {A : Type}
  (start : Algo Online.Oracle A) (placement : A → Placement.Checked) (x : A → Security.Public)
  (w : A → R1CS.Witness C.numWords)
  (after : A → Digest → Option Reference.Proof → Algo Online.Oracle Bool)

def view (sample : Algo Online.Oracle (Option Reference.Proof) → Online.Log →
    (Online.Log → Option Reference.Proof → ℝ) → ℝ) :=
  start.expect [] fun h a => 𝔼 r, 𝔼 m, 𝔼 d,
    sample (Review.prove dims (placement a) (x a) (w a) r m d).run h fun l out =>
      (after a d out).expect l fun _ yes => if yes then 1 else 0

theorem replace :
    |view dims start placement x w after Algo.expect -
      view dims start placement x w after independent| ≤
        (Reference.maxCalls start : ℝ) / 2^256 := by
  unfold view
  refine (priorBound _ _ _ _ 0 ?_).trans (by simp)
  intro h a
  rw [zero_add]
  refine (average _ _ (fun _ => _) ?_).trans (Fintype.expect_const _).le
  intro r
  refine (average _ _ (fun _ => _) ?_).trans (Fintype.expect_const _).le
  intro m
  let p := placement a
  let I := binary dims (x a)
  refine Attempt.challenges p.layout I (p.rsWord (w a) r + scatter m)
    (InnerSender.send I (p.rsBits (w a)) r.1) (InnerSender.order I (p.rsBits (w a)) r.1).unique
    (x a) h (fun d l out => (after a d out).expect l fun _ yes => if yes then 1 else 0) ?_
  intro d l out
  exact (boundedDraws _ _ _ (by intro _ yes; cases yes <;> simp)).1

end Review.RecoveryObserver
