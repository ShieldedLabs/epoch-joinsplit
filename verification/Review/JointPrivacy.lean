import Review.PositionLoss

/-! Sample the private pads and helpers together with the masked word.
The observer sees the inner ciphertext and both responses. The public
inner tape and the three bridge challenges are held fixed here. -/
noncomputable section
namespace Review.Fields
open DriftLab Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 250000
open Composition Privacy.Bridge
attribute [local irreducible] Finset.expect

variable (parent : Privacy.Trees.Parent) {C : R1CS.ChipCircuit}
  (dims : Dimensions C) (p : Placement.Checked) (x : Security.Public)
  (inner : InnerTape) (u a d : F)
  (after : Seeds → Digest → Option Outcome → Algo Online.Oracle Bool)

def reply (I : Circuit) (y : Seeds) := (response (inner.plan I) u y,a,d)

def realJoint {A : Type} (start : Algo Online.Oracle A)
    (observe : Seeds → A → Digest → Option Outcome → Algo Online.Oracle Bool) (w : R1CS.Witness C.numWords) :=
  let I := binary dims x
  𝔼 r : Seeds,
    let y := Privacy.Bridge.send (inner.clear I (p.rsBits w)) (inner.plan I) u r
    session (p.rsWord w r) x p.layout I (reply inner u a d I y) start (observe y)

def simJoint :=
  let I := binary dims x
  𝔼 y : Seeds, simulator parent (publicClaim p.layout I (reply inner u a d I y)) x (after y)

variable (kernel : Certified C) (w : R1CS.Witness C.numWords)
  (covers : Placement.covers p.data C)
  (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)

include covers sat in
theorem solves (r : Seeds) (m : Masks) :
    let I := binary kernel.dimensions x
    let y := Privacy.Bridge.send (inner.clear I (p.rsBits w)) (inner.plan I) u r
    (publicClaim p.layout I (reply inner u a d I y)).claim.holds (p.rsWord w r + scatter m) := by
  let e : PublicTape := ⟨inner,u,a,d,fun _ => none⟩
  intro I y
  apply (Equation.claim_iff (publicClaim p.layout I (reply inner u a d I y)) (p.rsWord w r + scatter m)).mpr
  have h := e.correct p.layout I (p.rsBits w) (fun b => p.rsWord w b + scatter m)
      (p.rsStatement kernel x w covers sat)
      (p.rsMasked (p.rsPlaced kernel x w covers sat inner) (fun _ => m)) r
  simpa only [Outer.Equation.holds,publicClaim,reply,PublicTape.claim,e,y] using h

theorem permute {A : Type} [Fintype A] [Nonempty A] (e : A ≃ A)
    (f g : A → ℝ) {ε : ℝ} (step : ∀ i, |f i - g (e i)| ≤ ε) :
    |(𝔼 i, f i) - 𝔼 i, g i| ≤ ε := by
  rw [← Fintype.expect_equiv e (fun i => g (e i)) g (fun _ => rfl)]
  exact (OuterProof.average _ _ (fun _ => ε) step).trans (Fintype.expect_const _).le

def Joint (width : C.publicWords = 26) :=
  ∀ (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords),
    Placement.covers p.data C →
    C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) w →
    ∀ (inner : InnerTape) (u a d : F), u ≠ 0 →
    ∀ (after : Seeds → Digest → Option Outcome → Algo Online.Oracle Bool),
      (∀ y id z, Reference.maxCalls (after y id (some z)) ≤ 2^63) →
      |realJoint dims p x inner u a d (.done ()) (fun y _ => after y) w - simJoint parent dims p x inner u a d after| ≤
        9216 / 100000

theorem jointPrivacy : Joint parent kernel.dimensions kernel.certificate.publicSize := by
  intro p x w covers sat inner u a d nz after cap
  let I := binary kernel.dimensions x
  let perm := exchange (inner.clear I (p.rsBits w)) (inner.plan I) nz
  unfold realJoint simJoint
  dsimp only
  apply permute perm
  intro r
  have h := attemptPrivacy parent (p.rsWord w r) x (after (perm r)) p.layout I
    (reply inner u a d I (perm r)) (solves p x inner u a d kernel w covers sat r) (cap (perm r))
  rw [independentLoss] at h
  refine h.trans ((add_le_add_right Tests.testLoss_le _).trans ?_)
  refine le_trans ?_ Tests.rounded
  rw [← add_assoc,← add_div]
  norm_num

end Review.Fields
