import Privacy.Query

/-! Joint privacy for any layout and any seed-indexed word.
On branches that can reach the outer test, every masked word must
solve the public bridge equation. No circuit certificate, witness
satisfaction or allocation check appears in this theorem. -/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete
open Drift.Core Ironwood.Composition Ironwood.Inner Bridge
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- A fixed accepted query pattern with fresh independent field draws.
The public release rule covers singular folds and terminal reconstruction. -/
structure Outer (n : ℕ) where
  base : Crossing.Input n → Plan
  release : Query.Draws n → Bool

/-- The outer query pattern can depend on the public inner message.
None means the position check failed. No proof is published on that branch. -/
structure PublicTape (n : ℕ) where
  inner : InnerTape
  u : F
  a : F
  d : F
  outer : Seeds → Option (Outer n)

namespace PublicTape
variable {n : ℕ} (e : PublicTape n) (L : Layout) (I : Circuit)
  (l : Log (Trees.Oracle F)) (D : Seeds → Query.Draws n → View → Trees.Observer F)
  (abort : ℝ) (w : DriftLab.Binary.Bits (N*128)) (t : Seeds → Word)

def claim (y : Seeds) : Claim :=
  let form := L.mixed I (response (e.inner.plan I) e.u y) e.a e.d
  ⟨Outer.Equation.dot form.coeff,form.offset⟩

/-- One certificate per public branch that passes the query check. -/
def Audited : Prop :=
  ∀ y o, e.outer y = some o → Nonempty (Query.Certificate o.base o.release (e.claim L I y))

def publish (y : Seeds) (observe : Query.Draws n → Plan → ℝ) :=
  match e.outer y with
  | none => abort
  | some o => (Draw.uniform (Query.Draws n)).mean fun z =>
      if o.release z then observe z (Query.prepare o.base z) else abort

def real := if e.u = 0 then abort else
  (Draw.uniform Seeds).mean fun p =>
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    e.publish abort y fun z v => v.tape.real l (D y z) (t p)

def simulate := if e.u = 0 then abort else
  (Draw.uniform Seeds).mean fun y =>
    e.publish abort y fun z v => v.tape.simulateFrom l (D y z) (e.claim L I y).dummy

private theorem branch (audit : e.Audited L I) (y : Seeds) (x : Word)
    (valid : ∀ m, (e.claim L I y).form (x + scatter m) = (e.claim L I y).target)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z v, Trees.Limited b (D y z v)) :
    |e.publish abort y (fun z v => v.tape.real l (D y z) x) -
     e.publish abort y (fun z v => v.tape.simulateFrom l (D y z) (e.claim L I y).dummy)| ≤
      Query.error a b := by
  unfold publish
  cases h : e.outer y with
  | none => simp only [sub_self,abs_zero]; unfold Query.error; positivity
  | some o =>
    obtain ⟨cert⟩ := audit y o h
    exact Query.privacy cert abort x valid l (D y) prior cap

theorem joint (audit : e.Audited L I) (solves : e.u ≠ 0 → ∀ p,
    let y := send (e.inner.clear I w) (e.inner.plan I) e.u p
    ∀ m, (e.claim L I y).form (t p + scatter m) = (e.claim L I y).target)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y z v, Trees.Limited b (D y z v)) :
    |e.real I l D abort w t - e.simulate L I l D abort| ≤
      Query.error a b := by
  unfold real simulate
  split
  · rw [sub_self,abs_zero]
    unfold Query.error
    positivity
  · rename_i nz
    let perm := exchange (e.inner.clear I w) (e.inner.plan I) nz
    rw [Tape.permutation perm (fun y => e.publish abort y fun z v =>
      v.tape.simulateFrom l (D y z) (e.claim L I y).dummy)]
    apply Tape.average
    intro p
    exact e.branch L I l D abort audit (send (e.inner.clear I w) (e.inner.plan I) e.u p)
      (t p) (solves nz p) prior (cap _)

end PublicTape
end Ironwood.Privacy.RS.Concrete
