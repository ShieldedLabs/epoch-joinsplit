import Review.Challenges.JointPrivacy

/-! Certified honest acceptance by the typed outer verifier. Once the
witness, pads and mask are fixed, the inner tape and all batching
challenges may depend on the first commitment and entry evaluations. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
open Composition Privacy.Bridge

theorem mixedValid (c : Concrete.Claim) (w : Word) (m : Masks) (α : F)
    (ok : c.claim.holds w) : (mixed m α w c).holds w := by
  have eq : c.lhs w = c.rhs := (Equation.claim_iff _ _).mp ok
  have h := Query.Running.dot_add (Query.Running.vector c.lhs) (scatter m) w α
  rw [Query.Running.dot_vector,eq] at h
  simpa only [mixed,Binary.Sum.holds,Binary.Sum.value,Equation.dot,Pi.zero_apply,
    LinearMap.coe_mk,AddHom.coe_mk,zero_mul,zero_add] using! h

structure Challenges where
  inner : InnerTape
  u : F
  a : F
  d : F
  weights : Masks
  alpha : F

variable {C : R1CS.ChipCircuit} (dims : Dimensions C)
  (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords)
  (r : Seeds) (m : Masks)

def honestClaim (draw : Online.Stamp → Online.EntryPin → Challenges)
    (stamp : Online.Stamp) (pin : Online.EntryPin) :=
  let I := binary dims x
  let k := draw stamp pin
  let y := Privacy.Bridge.send (k.inner.clear I (p.rsBits w)) (k.inner.plan I) k.u r
  compiled p.layout I (p.rsWord w r + scatter m) k.weights k.alpha
    (fun _ _ => reply k.inner k.u k.a k.d I y) stamp pin

def Complete (width : C.publicWords = 26) :=
  ∀ (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords),
    Placement.covers p.data C →
    C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) w →
    ∀ r m draw (h : Online.Log),
      let claim := honestClaim dims p x w r m draw
      (𝔼 id, (prove full (p.rsWord w r + scatter m) claim x id >>= fun z =>
        verifier z.1 z.2).run.expect h (fun _ out => if out.isSome then 0 else 1)) ≤
          255 / 2^128 + (h.length : ℝ) / 2^256

theorem jointComplete (kernel : Certified C) :
    Complete kernel.dimensions kernel.certificate.publicSize := by
  intro p x w covers sat r m draw h claim
  apply OuterProof.completeness
  intro stamp points
  dsimp only [claim,honestClaim]
  rw [compiled_eq]
  exact ⟨mixedValid _ _ _ _ (solves p x _ _ _ _ kernel w (p.of_cover kernel x w covers sat) r m),rfl⟩

end Review.Fields
