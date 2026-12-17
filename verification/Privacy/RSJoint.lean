import Privacy.RSTrial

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

/-- Rejection and proof release see only the public messages. Both
experiments use precisely this rule, including the optional trial. -/
def publish (y : Seeds) (observe : Plan → ℝ) :=
  match e.outer y with
  | none => abort
  | some v => v.release (e.claim L I y) abort (e.solver y) (observe v)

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
      (1 + a + b) / (2:ℝ)^128 := by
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
    cases branch : e.outer y with
    | none => simp only [sub_self,abs_zero]; positivity
    | some v =>
      have valid := solves nz p (by change (e.outer y).isSome = true; rw [branch]; rfl)
      exact v.private_release _ l (D y) abort _ (t p) valid prior (cap y)
end PublicTape
end Ironwood.Privacy.RS.Concrete
