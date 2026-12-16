import Privacy.RSTrial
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

/-- Sampling exhaustion and other public rejection rules are represented
by none. In particular an implementation may test a stronger condition
before the full-view test. -/
structure PublicTape where
  inner : InnerTape
  u : F
  a : F
  d : F
  outer : Seeds → Option Plan
  /-- Use the exact check or a fresh uniform trial after fixing the plan. -/
  solver : Seeds → Option Solver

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

def real := if e.u = 0 then abort else
  (Draw.uniform Seeds).mean fun p =>
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    match e.outer y with
    | none => abort
    | some v => v.release (e.claim L I y) abort (e.solver y) (v.tape.real l (D y) (t p))

def simulate := if e.u = 0 then abort else
  (Draw.uniform Seeds).mean fun y =>
    match e.outer y with
    | none => abort
    | some v => v.release (e.claim L I y) abort (e.solver y)
        (v.tape.simulateFrom l (D y) (e.claim L I y).dummy)

theorem joint (ok : DriftLab.R1CS.statement I (fun _ => w) () w)
    (placed : Placed L I (e.inner.proof I w).2 t)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y z, Trees.Limited b (D y z)) :
    |e.real L I l D abort w t - e.simulate L I l D abort| ≤
      (1 + a + b) / (2:ℝ)^128 := by
  unfold real simulate
  split
  · rw [sub_self,abs_zero]
    positivity
  · rename_i nz
    let perm := exchange (e.inner.clear I w) (e.inner.plan I) nz
    rw [Tape.permutation perm (fun y => match e.outer y with
      | none => abort | some v => v.release (e.claim L I y) abort (e.solver y)
        (v.tape.simulateFrom l (D y) (e.claim L I y).dummy))]
    apply Tape.average
    intro p
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    have eq : perm p = y := rfl
    dsimp only
    rw [eq]
    change |(match e.outer y with
      | none => abort | some v => v.release (e.claim L I y) abort (e.solver y) (v.tape.real l (D y) (t p))) - _| ≤ _
    cases e.outer y with
    | none => simp only [sub_self,abs_zero]; positivity
    | some v => exact v.private_release _ l (D y) abort _ (t p) (e.correct L I w t ok placed p) prior (cap y)
end PublicTape
end Ironwood.Privacy.RS.Concrete

namespace Ironwood.Boundary.RSM2
open Drift.Core Ironwood.Privacy Ironwood.Privacy.RS Ironwood.Privacy.RS.Concrete
open Ironwood.Privacy.Bridge Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- No witness, assignment or transfer enters the right-hand experiment.
This uses the ideal challenge tape and ideal Merkle oracles. -/
theorem privacy (p : Placement.Checked) {C : R1CS.ChipCircuit} (kernel : Certified C)
    (x : Security.Public) (w : R1CS.Witness C.numWords) (coverage : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
    {Ω : Type} (coins : Draw Ω) (run : Ω → PublicTape) (l : Log (Trees.Oracle F))
    (after : Ω → Seeds → Concrete.View → Trees.Observer F) (abort : ℝ)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y v, Trees.Limited b (after z y v)) :
    let I := binary kernel.dimensions x
    |coins.mean (fun z => (run z).real p.layout I l (after z) abort (p.rsBits w) (p.rsWord w)) -
      coins.mean (fun z => (run z).simulate p.layout I l (after z) abort)| ≤
        (1 + a + b) / (2:ℝ)^128 :=
  Tape.average _ _ _ fun z =>
    (run z).joint p.layout _ l (after z) abort _ _ (p.rsStatement kernel x w coverage sat)
      (p.rsPlaced kernel x w coverage sat _) prior (cap z)

end Ironwood.Boundary.RSM2
