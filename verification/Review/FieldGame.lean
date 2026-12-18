import Review.PublicWork

/-! For a fixed affine bridge claim, the field view and three cached
trees suffice to reproduce the structured prover and every subsequent
online observation. Only the trees still hash the private word. -/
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

variable (o : Query.Sender) (c : Concrete.Claim) (z : Query.Draws Query.OOD.count)
    (w : Composition.Word) (ids : Trials) (publicInput : Security.Public) (id : Digest)
    (l : Online.Log) (observe : Outcome → Algo Online.Oracle Bool)

def watch (d : Concrete.View) (a : Tree 20) (b : Tree 18) (e : Tree 17) (r : History) :=
  publicWork o c z ids publicInput id l a b e (fun h y =>
    𝔼 u : (Post.coins (observe y)).carrier,
      (Post.run (observe y) u h).expect r fun _ yes => if yes then 1 else 0) d

def fieldGame :=
  let p := o.plan c z
  (Forest.realTree p.tape.first w LaneCodec.first).expect (Online.raw l) fun r₁ a =>
  (Forest.realTree p.tape.middle w LaneCodec.second).expect r₁ fun r₂ b =>
  (Forest.realTree p.tape.last w LaneCodec.third).expect r₂ fun r₃ e =>
    watch o c z ids publicInput id l observe (p.view w) a b e r₃

theorem fieldLaw (k : Controls) (m : Masks) (α : F) (x : Three) :
    fixedDraw k m α w x ids (fun _ _ => c) publicInput id l
      (fun h y => (observe y).expect h fun _ yes => if yes then 1 else 0) =
    fieldGame (k.sender (winners x)) c (points m α x) w ids publicInput id l observe := by
  let score := fun (r : History) h y =>
    𝔼 u : (Post.coins (observe y)).carrier,
      (Post.run (observe y) u h).expect r fun _ yes => if yes then (1:ℝ) else 0
  rw [cacheLaw k m α w x ids c publicInput id l _ score
    (fun _ _ _ y ok => Post.law (observe y) ok (fun yes => if yes then 1 else 0))]
  unfold fieldGame watch
  apply congrArg
  funext r₁ a
  apply congrArg
  funext r₂ b
  apply congrArg
  funext r₃ e
  exact viewLaw c ids publicInput id l a b e (score r₃) k m α w x

end Review.Fields
