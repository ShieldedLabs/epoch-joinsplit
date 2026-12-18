import Privacy.RSJoint
import Boundary.PrivacyPlacement

/-! Recovery instance of joint privacy. The checked allocation and
satisfying assignment establish the bridge equation for every seed and mask. -/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete.PublicTape
open Ironwood.Composition Bridge
variable (e : PublicTape) (L : Layout) (I : Circuit)
  (w : DriftLab.Binary.Bits (N*128)) (t : Seeds → Word)

theorem correct (ok : DriftLab.R1CS.statement I (fun _ => w) () w)
    (placed : Placed L I (e.inner.proof I w).2 t) (p : Seeds) :
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    (e.claim L I y).form (t p) = (e.claim L I y).target := by
  have h := mixed_valid I e.a e.d placed (e.inner.correct I w ok) e.u p
  dsimp only at h
  rw [(L.mixed I _ e.a e.d).correct,CharTwo.add_eq_zero] at h
  exact h.symm

end Ironwood.Privacy.RS.Concrete.PublicTape

namespace Ironwood.Boundary
open Drift.Core Ironwood.Privacy Ironwood.Privacy.RS Ironwood.Privacy.RS.Concrete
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
theorem privacy (p : Placement.Checked) {C : R1CS.ChipCircuit} (kernel : Certified C)
    (x : Security.Public) (w : R1CS.Witness C.numWords) (coverage : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
    {Ω : Type} (coins : Draw Ω) (run : Ω → PublicTape)
    (l : Log (Trees.Oracle F))
    (after : Ω → Seeds → Query.Draws Query.OOD.count → Concrete.View → Trees.Observer F) (abort : ℝ)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y r v, Trees.Limited b (after z y r v)) :
    let I := binary kernel.dimensions x
    |coins.mean (fun z => (run z).real p.layout I l (after z) abort (p.rsBits w) (p.rsWord w)) -
      coins.mean (fun z => (run z).simulate p.layout I l (after z) abort)| ≤
        Query.error a b :=
  Tape.average _ _ _ fun z =>
    (run z).joint p.layout _ l (after z) abort _ _
      (fun _ seed m => (run z).correct p.layout _ _ (fun a => p.rsWord w a + scatter m)
        (p.rsStatement kernel x w coverage sat)
        (p.rsMasked (p.rsPlaced kernel x w coverage sat _) (fun _ => m)) seed) prior (cap z)

end Ironwood.Boundary
