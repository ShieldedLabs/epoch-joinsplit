import Privacy.RSJoint
import Boundary.PrivacyPlacement

/-! Recovery instance of joint privacy. The checked allocation and
satisfying assignment establish the bridge equation for every seed and mask. -/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete.PublicTape
open Ironwood.Composition Bridge
variable (e : PublicTape) (L : Layout) (I : Circuit)
  (w : Drift.Binary.Bits (N*128)) (t : Seeds → Word)

theorem correct (ok : Ironwood.BinaryR1CS.statement I (fun _ => w) () w)
    (placed : Placed L I (e.inner.proof I w).2 t) (p : Seeds) :
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    (e.claim L I y).lhs (t p) = (e.claim L I y).rhs := by
  have h := mixed_valid I e.a e.d placed (e.inner.correct I w ok) e.u p
  dsimp only at h
  rw [(L.mixed I _ e.a e.d).correct,CharTwo.add_eq_zero] at h
  exact h.symm

open Query
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 800000

/-- The first equation compiled by the verifier, with the mask
coordinates and multiplier exposed independently of later folds. -/
theorem mixedClaim (r : Response) (a d : F) (m : Masks) (alpha mu : F) :
    let f := L.mixed I r a d
    let b : Batch := ⟨r,a,d,scatter m,mu⟩
    L.claim I b alpha =
      ⟨0,Running.vector (Outer.Equation.dot f.coeff) + alpha • scatter m,f.offset + alpha * mu⟩ := by
  intro f b
  have coeff : Running.vector (Outer.Equation.dot f.coeff) = f.coeff := by
    funext i j
    simp [Running.vector,Outer.Equation.dot,Outer.Equation.basisVector,ite_and]
  rw [coeff]
  change (⟨0,f.coeff + alpha • (b.weights + 0),f.offset + alpha * (0 + mu)⟩ :
    Composition.Claim) = _
  rw [zero_add,add_zero]

/-- The privacy sender starts from the bridge equation. After including
the public mask sum and multiplier, its first fold uses exactly the
equation checked by the Recovery verifier, for every message and draw. -/
theorem firstClaim (y : Seeds) (o : Sender) (z : Draws OOD.count) (mu : F) :
    let c := e.claim L I y
    let b : Batch := ⟨response (e.inner.plan I) e.u y,e.a,e.d,scatter (Draws.weights z),mu⟩
    L.claim I b (Draws.alpha z) =
      ⟨0,(o.plan c z).first.coeff ⟨3,by decide⟩,c.rhs + Draws.alpha z * mu⟩ := by
  intro c b
  let p := o.base c (Draws.ordinary z)
  have start : p.first.coeff ⟨3,by decide⟩ = Running.vector c.lhs := by
    have top : Running.run o.first p.first.fresh c.lhs S₁.shape.depth le_rfl = c.lhs := by
      unfold Running.run
      exact Nat.decreasingInduction_self ..
    exact congrArg Running.vector top
  have first : (o.plan c z).first.coeff ⟨3,by decide⟩ = Running.vector c.lhs + Draws.alpha z • b.weights := by
    rw [← start]
    funext i j
    exact congrArg (fun u => p.first.coeff ⟨3,by decide⟩ i j + Draws.alpha z * u)
      (Fold.start p (Draws.weights z) i j).symm
  rw [first]
  exact mixedClaim L I b.response e.a e.d (Draws.weights z) (Draws.alpha z) mu

end Ironwood.Privacy.RS.Concrete.PublicTape

namespace Ironwood.Boundary
open Drift.Probability IdealLeaf Ironwood.Privacy Ironwood.Privacy.RS Ironwood.Privacy.RS.Concrete
open Ironwood.Privacy.Bridge Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- Recovery privacy for one attempt with ideal challenges and indexed
leaf hashing. Fix the public transaction and any satisfying assignment.
The observer's acceptance probability changes by at most Query.error
when the sender is replaced by PublicTape.simulate, which receives no
witness. Query.budget makes this strictly less than 2⁻²³³ for up to
2¹²⁸ prior and subsequent leaf queries combined. -/
def Private {C : R1CS.ChipCircuit} (dims : Dimensions C) (width : C.publicWords = 26) : Prop :=
  ∀ (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords),
    Placement.covers p.data C →
    C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) w →
    ∀ {Ω : Type} (coins : Draw Ω) (run : Ω → PublicTape)
      (l : Log (Trees.Oracle F))
      (after : Ω → Seeds → Query.Draws Query.OOD.count → Concrete.View → Trees.Observer F)
      (abort : ℝ) {a b : ℕ}, l.length ≤ a → (∀ z y r v, Trees.Limited b (after z y r v)) →
      let I := binary dims x
      |coins.mean (fun z => (run z).real p.layout I l (after z) abort (p.rsBits w) (p.rsWord w)) -
       coins.mean (fun z => (run z).simulate p.layout I l (after z) abort)| ≤ Query.error a b

theorem privacy {C : R1CS.ChipCircuit} (kernel : Certified C) :
    Private kernel.dimensions kernel.certificate.publicSize :=
  fun p x w coverage sat _ coins run l after abort _ _ prior cap =>
    let ok := p.of_cover kernel x w coverage sat
  Tape.average coins _ _ fun z =>
    (run z).joint p.layout _ l (after z) abort _ _
      (fun _ seed m => (run z).correct p.layout _ _ (fun a => p.rsWord w a + scatter m)
        (p.rsStatement kernel x w ok)
        (p.rsMasked (p.rsPlaced kernel x w ok _) (fun _ => m)) seed) prior (cap z)

end Ironwood.Boundary
