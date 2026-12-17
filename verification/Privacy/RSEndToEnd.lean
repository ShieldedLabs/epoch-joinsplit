import Privacy.RSTrial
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

/-- Only the standard profile has an optional randomized trial.
The tight rule takes no solver or random input. -/
inductive Gate : Mask.Profile → Type where
  | tight : Gate .tight
  | standard : Option Solver → Gate .standard

def allowance : Mask.Profile → ℝ
  | .tight => 0
  | .standard => 1

variable {profile : Mask.Profile}

def Gate.release (claim : Claim) (abort : ℝ) :
    Gate profile → Plan profile → ℝ → ℝ
  | .tight, p, value => if p.Check claim then value else abort
  | .standard solve, p, value => p.release claim abort solve value

theorem Gate.private_release (g : Gate profile) (p : Plan profile) (c : Claim)
    (l : Log (Trees.Oracle F)) (D : View → Trees.Observer F) (abort : ℝ)
    (x : Word) (hx : c.form x = c.target)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y, Trees.Limited b (D y)) :
    |g.release c abort p (p.tape.real l D x) -
      g.release c abort p (p.tape.simulateFrom l D c.dummy)| ≤
      (allowance profile + a + b) / (2:ℝ)^128 := by
  cases g with
  | standard solve => exact p.private_release c l D abort solve x hx prior cap
  | tight =>
    simp only [release, allowance, zero_add]
    split
    · rename_i ok
      exact p.privacy c ok.pass l D x hx prior cap
    · rw [sub_self,abs_zero]; positivity

/-- A rejected public challenge tape releases no proof. -/
structure PublicTape (profile : Mask.Profile) where
  inner : InnerTape
  u : F
  a : F
  d : F
  outer : Seeds → Option (Plan profile)
  gate : Seeds → Gate profile

namespace PublicTape
variable (e : PublicTape profile) (L : Layout) (I : Circuit)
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
experiments use precisely this rule, including the optional trial. -/
def publish (y : Seeds) (observe : Plan profile → ℝ) :=
  match e.outer y with
  | none => abort
  | some v => (e.gate y).release (e.claim L I y) abort v (observe v)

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
      (allowance profile + a + b) / (2:ℝ)^128 := by
  have nonneg : 0 ≤ allowance profile := by cases profile <;> simp [allowance]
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
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    change |e.publish L I abort y _ - e.publish L I abort y _| ≤ _
    unfold publish
    cases e.outer y with
    | none => simp only [sub_self,abs_zero]; positivity
    | some v => exact (e.gate y).private_release v _ l (D y) abort (t p) (e.correct L I w t ok placed p) prior (cap y)
/-- Joint field inversion, before the Merkle digests. Fix a public tape
and a released inner message y. The OTP and helpers recover one seed.
This fixes the outer offset even when the outer plan depends on y.
For each spare value and independent field vector there is one mask draw. -/
theorem uniqueFields (e : PublicTape .tight) (nz : e.u ≠ 0)
    (y : Seeds) (fields : Wire) (a : F)
    (accepted : ∃ p, e.outer y = some p ∧ p.Check (e.claim L I y)) :
    ∃! coins : Seeds × Masks .tight,
      send (e.inner.clear I w) (e.inner.plan I) e.u coins.1 = y ∧
      (e.outer y).map (fun p => p.wire (t coins.1 + scatter .tight coins.2)) = some fields ∧
      coins.2 spare = a := by
  obtain ⟨p,chosen,ok⟩ := accepted
  let perm := exchange (e.inner.clear I w) (e.inner.plan I) nz
  obtain ⟨r,hr,uniq⟩ := ok.unique (t (perm.symm y)) fields a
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
theorem privacy {profile : Mask.Profile} (p : Placement.Checked profile) {C : R1CS.ChipCircuit} (kernel : Certified C)
    (x : Security.Public) (w : R1CS.Witness C.numWords) (coverage : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
    {Ω : Type} (coins : Draw Ω) (run : Ω → PublicTape profile) (l : Log (Trees.Oracle F))
    (after : Ω → Seeds → Concrete.View → Trees.Observer F) (abort : ℝ)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y v, Trees.Limited b (after z y v)) :
    let I := binary kernel.dimensions x
    |coins.mean (fun z => (run z).real p.layout I l (after z) abort (p.rsBits w) (p.rsWord w)) -
      coins.mean (fun z => (run z).simulate p.layout I l (after z) abort)| ≤
        (allowance profile + a + b) / (2:ℝ)^128 :=
  Tape.average _ _ _ fun z =>
    (run z).joint p.layout _ l (after z) abort _ _ (p.rsStatement kernel x w coverage sat)
      (p.rsPlaced kernel x w coverage sat _) prior (cap z)

/-- Deterministic tight release. Internal hashing is an arbitrary public
function. The sole distinguishing charge is for private leaf guesses. -/
theorem tightPrivacy (p : Placement.Checked .tight) {C : R1CS.ChipCircuit} (kernel : Certified C)
    (x : Security.Public) (w : R1CS.Witness C.numWords) (coverage : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
    {Ω : Type} (coins : Draw Ω) (run : Ω → PublicTape .tight) (l : Log (Trees.Oracle F))
    (after : Ω → Seeds → Concrete.View → Trees.Observer F) (abort : ℝ)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y v, Trees.Limited b (after z y v)) :
    let I := binary kernel.dimensions x
    |coins.mean (fun z => (run z).real p.layout I l (after z) abort (p.rsBits w) (p.rsWord w)) -
      coins.mean (fun z => (run z).simulate p.layout I l (after z) abort)| ≤
        ((a:ℝ) + b) / (2:ℝ)^128 := by
  simpa only [allowance,zero_add] using privacy p kernel x w coverage sat coins run l after abort prior cap

end Ironwood.Boundary.RSM2
