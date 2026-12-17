import Privacy.Bijection
import Boundary.PrivacyPlacement

/-! Joint privacy of the RSM2 ideal sender. The real experiment starts
with a satisfying circuit witness and the checked placement. All public
choices are fixed independently of private coins, except for explicit
dependence on the ciphertext and the two helper responses. -/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete
open Drift.Core Ironwood.Composition Ironwood.Inner Bridge
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- A rejected public challenge tape releases no proof. -/
structure PublicTape where
  inner : InnerTape
  u : F
  a : F
  d : F
  outer : Seeds → Option Plan

namespace PublicTape
variable (e : PublicTape) (L : Layout) (I : Circuit)
  (l : Log (Trees.Oracle F)) (D : Seeds → View → Trees.Observer F)
  (abort : ℝ) (w : DriftLab.Binary.Bits (N*128)) (t : Seeds → Word)

def claim (y : Seeds) : Claim :=
  let form := L.mixed I (response (e.inner.plan I) e.u y) e.a e.d
  ⟨Outer.Equation.dot form.coeff,form.offset⟩

theorem correct (ok : DriftLab.R1CS.statement I (fun _ => w) () w)
    (placed : Placed L I (e.inner.proof I w).2 t) (p : Seeds) :
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    (e.claim L I y).form (t p) = (e.claim L I y).target := by
  have h := mixed_valid I e.a e.d placed (e.inner.correct I w ok) e.u p
  dsimp only at h
  rw [(L.mixed I _ e.a e.d).correct,CharTwo.add_eq_zero] at h
  exact h.symm

/-- Rejection and proof release see only the public messages. Both
experiments use the same deterministic check. -/
def publish (y : Seeds) (observe : Plan → ℝ) :=
  match e.outer y with
  | none => abort
  | some v => if v.Check (e.claim L I y) then observe v else abort

private theorem release (y : Seeds) (x : Word)
    (valid : (e.claim L I y).form x = (e.claim L I y).target)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z, Trees.Limited b (D y z)) :
    |e.publish L I abort y (fun v => v.tape.real l (D y) x) -
      e.publish L I abort y (fun v => v.tape.simulateFrom l (D y) (e.claim L I y).dummy)| ≤
      ((a:ℝ) + b) / (2:ℝ)^128 := by
  unfold publish
  cases e.outer y with
  | none => simp only [sub_self,abs_zero]; positivity
  | some v =>
    by_cases pass : v.Check (e.claim L I y)
    · simp only [pass, ite_true]
      exact pass.privacy l (D y) x valid prior cap
    · simp only [pass, ite_false, sub_self, abs_zero]; positivity

def real := if e.u = 0 then abort else
  (Draw.uniform Seeds).mean fun p =>
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    e.publish L I abort y fun v => v.tape.real l (D y) (t p)

def simulate := if e.u = 0 then abort else
  (Draw.uniform Seeds).mean fun y =>
    e.publish L I abort y fun v => v.tape.simulateFrom l (D y) (e.claim L I y).dummy

theorem joint (ok : DriftLab.R1CS.statement I (fun _ => w) () w)
    (placed : Placed L I (e.inner.proof I w).2 t)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y z, Trees.Limited b (D y z)) :
    |e.real L I l D abort w t - e.simulate L I l D abort| ≤
      ((a:ℝ) + b) / (2:ℝ)^128 := by
  unfold real simulate
  split
  · rw [sub_self,abs_zero]
    positivity
  · rename_i nz
    let perm := exchange (e.inner.clear I w) (e.inner.plan I) nz
    rw [Tape.permutation perm (fun y => e.publish L I abort y fun v =>
      v.tape.simulateFrom l (D y) (e.claim L I y).dummy)]
    apply Tape.average
    intro p
    exact e.release L I l D abort (send (e.inner.clear I w) (e.inner.plan I) e.u p)
      (t p) (e.correct L I w t ok placed p) prior (cap _)

/-- Joint field inversion, before the Merkle digests. Fix a public tape
and a released inner message y. The OTP and helpers recover one seed.
This fixes the outer offset even when the outer plan depends on y.
For each spare value and independent field vector there is one mask draw. -/
theorem uniqueFields (e : PublicTape) (nz : e.u ≠ 0)
    (y : Seeds) (fields : Wire) (a : F)
    (accepted : ∃ p, e.outer y = some p ∧ p.Check (e.claim L I y)) :
    ∃! coins : Seeds × Masks,
      send (e.inner.clear I w) (e.inner.plan I) e.u coins.1 = y ∧
      (e.outer y).map (fun p => p.wire (t coins.1 + scatter coins.2)) = some fields ∧
      coins.2 spare = a := by
  obtain ⟨p,chosen,ok⟩ := accepted
  let perm := exchange (e.inner.clear I w) (e.inner.plan I) nz
  obtain ⟨r,hr,uniq⟩ := ok.rank.unique (t (perm.symm y)) fields a
  simp only [chosen,Option.map_some,Option.some.injEq]
  refine ⟨(perm.symm y,r),⟨perm.apply_symm_apply y,hr⟩,?_⟩
  rintro ⟨s,m⟩ ⟨hs,hm⟩
  have eq : s = perm.symm y := perm.injective (hs.trans (perm.apply_symm_apply y).symm)
  subst s
  exact Prod.ext rfl (uniq m hm)

end PublicTape
end Ironwood.Privacy.RS.Concrete

namespace Ironwood.Boundary.RSM2
open Drift.Core Ironwood.Privacy Ironwood.Privacy.RS Ironwood.Privacy.RS.Concrete
open Ironwood.Privacy.Bridge Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- No witness, assignment or transfer enters the right-hand experiment.
This uses the ideal challenge tape and an ideal leaf oracle. -/
theorem privacy (p : Placement.Checked) {C : R1CS.ChipCircuit} (kernel : Certified C)
    (x : Security.Public) (w : R1CS.Witness C.numWords) (coverage : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
    {Ω : Type} (coins : Draw Ω) (run : Ω → PublicTape) (l : Log (Trees.Oracle F))
    (after : Ω → Seeds → Concrete.View → Trees.Observer F) (abort : ℝ)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y v, Trees.Limited b (after z y v)) :
    let I := binary kernel.dimensions x
    |coins.mean (fun z => (run z).real p.layout I l (after z) abort (p.rsBits w) (p.rsWord w)) -
      coins.mean (fun z => (run z).simulate p.layout I l (after z) abort)| ≤
        ((a:ℝ) + b) / (2:ℝ)^128 :=
  Tape.average _ _ _ fun z =>
    (run z).joint p.layout _ l (after z) abort _ _ (p.rsStatement kernel x w coverage sat)
      (p.rsPlaced kernel x w coverage sat _) prior (cap z)

end Ironwood.Boundary.RSM2
