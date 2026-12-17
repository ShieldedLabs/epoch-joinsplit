import Privacy.Bijection

/-! Joint privacy for any layout and any seed-indexed word.
On branches that can reach the outer test, the unmasked word must
solve the public bridge equation. No circuit certificate, witness
satisfaction or allocation check appears in this theorem. -/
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

/-- Rejection and proof release see only the public messages. Both
experiments use the same deterministic check. -/
def publish (y : Seeds) (observe : Plan → ℝ) :=
  match e.outer y with
  | none => abort
  | some v => if v.Check (e.claim L I y) then observe v else abort

private theorem release (y : Seeds) (x : Word)
    (valid : (e.outer y).isSome → (e.claim L I y).form x = (e.claim L I y).target)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z, Trees.Limited b (D y z)) :
    |e.publish L I abort y (fun v => v.tape.real l (D y) x) -
      e.publish L I abort y (fun v => v.tape.simulateFrom l (D y) (e.claim L I y).dummy)| ≤
      ((a:ℝ) + b) / (2:ℝ)^128 := by
  unfold publish
  cases branch : e.outer y with
  | none => simp only [sub_self,abs_zero]; positivity
  | some v =>
    by_cases pass : v.Check (e.claim L I y)
    · simp only [pass, ite_true]
      exact pass.privacy l (D y) x (valid (by rw [branch]; rfl)) prior cap
    · simp only [pass, ite_false, sub_self, abs_zero]; positivity

def real := if e.u = 0 then abort else
  (Draw.uniform Seeds).mean fun p =>
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    e.publish L I abort y fun v => v.tape.real l (D y) (t p)

def simulate := if e.u = 0 then abort else
  (Draw.uniform Seeds).mean fun y =>
    e.publish L I abort y fun v => v.tape.simulateFrom l (D y) (e.claim L I y).dummy

theorem joint (solves : e.u ≠ 0 → ∀ p,
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    (e.outer y).isSome → (e.claim L I y).form (t p) = (e.claim L I y).target)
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
    specialize solves nz p
    dsimp only at solves
    exact e.release L I l D abort (send (e.inner.clear I w) (e.inner.plan I) e.u p)
      (t p) solves prior (cap _)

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
