import Review.Sender.InnerHonest

/-! One Recovery attempt, including every search and the final check.
Any fixed honest randomness for the pads, helpers and mask works. -/
noncomputable section
namespace Review
open Drift Ironwood Boundary Privacy.RS Privacy.RS.Concrete
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500

variable {C : R1CS.ChipCircuit} (dims : Dimensions C)

def prove (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords)
    (r : Privacy.Bridge.Seeds) (m : Masks) :=
  let I := binary dims x
  Attempt.prove p.layout I (p.rsWord w r + scatter m) (InnerSender.send I (p.rsBits w) r.1) x

/-- The prior log may be arbitrary. Only the session identifier and
fresh oracle replies are averaged. Refusal counts as failure. -/
def Complete (width : C.publicWords = 26) : Prop :=
  ∀ (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords),
    Placement.covers p.data C →
    C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) w →
    ∀ r m (h : Online.Log),
      (𝔼 id, (prove dims p x w r m id >>= fun proof =>
        check (key dims) p.layout x proof).run.expect h (fun _ out => if out.isSome then 0 else 1)) ≤
          289 / 2^128 + (h.length : ℝ) / 2^256

attribute [local irreducible] InnerSender.send Attempt.prove
theorem complete (kernel : Certified C) :
    Complete kernel.dimensions kernel.certificate.publicSize := by
  intro p x w covers sat r m h
  have order := InnerSender.order (binary kernel.dimensions x) (p.rsBits w) r.1
  refine (Attempt.certified kernel p x w (p.of_cover kernel x w covers sat) r m
    (InnerSender.send (binary kernel.dimensions x) (p.rsBits w) r.1) order.unique
    (InnerSender.honest (binary kernel.dimensions x) (p.rsBits w) r.1) h).trans ?_
  have bound := order.loss
  norm_num [Sender.unitLoss] at bound
  exact add_le_add_left ((add_le_add_left bound _).trans (by norm_num)) _

end Review
