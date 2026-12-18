import Review.AttemptRisk
import Boundary.PrivacyPlacement

/-! The only algebraic obligation on the inner sender is to encrypt
the honest messages for the tape it actually used. The checked circuit
and placement then imply the bridge equation for the committed word. -/
noncomputable section
namespace Review.Attempt
open DriftLab Ironwood Boundary Check Composition OuterProof Outer Online
open FiatShamir.Blake3 (Digest)
open Outer.Family (slice)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
open Privacy.Bridge Privacy.RS Privacy.RS.Concrete

def HonestInner (I : Circuit) (bits : Binary.Bits (N*128)) (pads : Pads) (make : InnerProgram) :=
  ∀ h m z, Pass h make (m,z) → Pass h (verifyInner I m) z ∧
    ∃ t : InnerTape, z = t.plan I m.cipher ∧ m.cipher = (t.clear I bits).unmask pads

private theorem validPlaced {L : Layout} {I : Circuit} {words : Packed} {f : Seeds → Word}
    {clear : Pads} {plan : Pads → Composition.Plan} (placed : Placed L I words f)
    (ok : Privacy.Bridge.Correct words clear plan) (r : Seeds) (c : Pads)
    (cipher : c = clear.unmask r.1) : Batching.Valid (L.opening I (f r)) (plan c) := by
  unfold Batching.Valid
  rw [placed.helper,placed.first,placed.second,placed.pads,placed.packed]
  refine ⟨rfl,?_⟩
  obtain ⟨eq,holds⟩ := ok c
  have dec : (plan c).cipher.unmask r.1 = clear := by
    rw [eq,cipher,Inner.Scalars.unmask_comm,Inner.Scalars.unmask_comm clear]
    exact cancel _ _
  exact holds.trans (congrArg (Inner.score Inner.gf128Grid (plan c).coins) dec.symm)

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (p : Placement.Checked)
  (x : Security.Public) (w : R1CS.Witness C.numWords)
  (covers : Placement.covers p.data C)
  (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
  (r : Seeds) (m : Masks) (make : InnerProgram)

include covers sat in
theorem correct (honest : HonestInner (binary kernel.dimensions x) (p.rsBits w) r.1 make) :
    Correct p.layout (binary kernel.dimensions x) (p.rsWord w r + scatter m) make := by
  intro h msg z sent
  obtain ⟨seen,t,rfl,cipher⟩ := honest h msg z sent
  refine ⟨seen,?_⟩
  exact validPlaced (p.rsMasked (p.rsPlaced kernel x w covers sat t) (fun _ => m))
    (t.correct _ _ (p.rsStatement kernel x w covers sat)) r msg.cipher cipher

include covers sat in
theorem certified (unique : Sender.unique (fun _ => True) make.run)
    (honest : HonestInner (binary kernel.dimensions x) (p.rsBits w) r.1 make) (h : Online.Log) :
    (𝔼 id, (prove p.layout (binary kernel.dimensions x) (p.rsWord w r + scatter m) make x id >>=
      fun proof => check (key kernel.dimensions) p.layout x proof).run.expect h
        (fun _ out => if out.isSome then 0 else 1)) ≤
      risk make (fun _ => 0) + 258 / 2^128 + (h.length : ℝ) / 2^256 :=
  complete _ _ _ _ _ unique (correct kernel p x w covers sat r m make honest) h

end Review.Attempt
