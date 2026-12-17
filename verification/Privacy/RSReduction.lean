import Privacy.RSBlocks
import Privacy.RSEndToEnd

/-! Compare two views by subtracting them. On a zero difference in
the reduced coordinates, every disclosed sumcheck coefficient and
retired evaluation cancels. Only the running pairing remains. -/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete
open Drift.Core Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

def Plan.announcement (p : Plan .standard) (w : Word) : F := (p.view w).1

/-- What a reduced rank check must certify on this very plan.
The blocks use the plan's mask addresses, encoders and opened sets.
Only the field coordinates change. Work with differences throughout,
so the public bridge target cancels. -/
structure Certificate {Y : Type} [AddCommGroup Y] [Module F Y]
    (t : Tape .standard Y) (mask : Word → F) (c : Claim) where
  blocks : Blocks t
  reduced : ∀ i, blocks.Reduced i
  alpha : Fˣ
  fold : Fin 13 → Fˣ
  pairing : Word → Fin 14 → F
  start : ∀ x, c.form x = 0 → ∀ r,
    let w := x - t.scatter r
    pairing w 0 = (alpha : F) * mask w
  step : ∀ w, blocks.view w = 0 → ∀ i,
    pairing w (Fin.succ i) = (fold i : F) * pairing w i.castSucc
  finish : ∀ w, blocks.view w = 0 → pairing w (Fin.last 13) = 0
  fields : ∀ w, blocks.view w = 0 → mask w = 0 → t.view w = 0

/-- Equality of reduced coordinates implies equality of the full field
view. Each nonzero fold preserves whether the pairing difference is zero.
The terminal column fixes the last pairing and the bridge fixes the first. -/
theorem Certificate.replay {Y : Type} [AddCommGroup Y] [Module F Y]
    {t : Tape .standard Y} {mask : Word → F} {c : Claim} (s : Certificate t mask c)
    (x : Word) (hx : c.form x = 0) (r : Masks .standard)
    (same : s.blocks.view (t.scatter r) = s.blocks.view x) :
    t.view (t.scatter r) = t.view x := by
  let w := x - t.scatter r
  have zero : s.blocks.view w = 0 := by simp only [w,map_sub,same,sub_self]
  have trace (i : Fin 14) : s.pairing w i = 0 ↔ s.pairing w 0 = 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [s.step w zero i,mul_eq_zero,or_iff_right (s.fold i).ne_zero,ih]
  have first := (trace _).mp (s.finish w zero)
  have start : s.pairing w 0 = (s.alpha : F) * mask w := s.start x hx r
  rw [start] at first
  have all := s.fields w zero ((mul_eq_zero.mp first).resolve_left s.alpha.ne_zero)
  exact (sub_eq_zero.mp ((map_sub t.view x (t.scatter r)).symm.trans all)).symm

abbrev Reduction (p : Plan .standard) (c : Claim) := Certificate p.tape p.announcement c

namespace Reduction
variable {p : Plan .standard} {c : Claim} (s : Reduction p c)
include s

/-- The same lift gives a match for each displacement and, at zero,
a direction invisible in every field that moves all hidden leaves. -/
theorem pass : p.pass c := by
  have lift (x : Word) (hx : c.form x = 0) :
      ∃ r, p.view (scatter .standard r) = p.view x ∧ Blocks.Moved p.tape 14 r := by
    obtain ⟨r,same,moved⟩ := s.blocks.fill s.reduced (s.blocks.view x)
    exact ⟨r,s.replay x hx r same,moved⟩
  constructor
  · rintro _ ⟨x,rfl⟩
    obtain ⟨r,eq,_⟩ := lift x x.property
    exact ⟨r,eq⟩
  · obtain ⟨r,eq,a,b,d⟩ := lift 0 (map_zero _)
    exact ⟨r,eq.trans (map_zero _),d (by decide),b (by decide),a (by decide)⟩

end Reduction

/-- A successful deterministic check can publish directly if its local
identities hold. This rewrites the shared release step of both the real
and the simulated experiment. It does not certify any Rust matrix. -/
theorem PublicTape.publish_reduced (e : PublicTape .standard) (L : Layout) (I : Circuit)
    (y : Bridge.Seeds) {p : Plan .standard} (chosen : e.outer y = some p) (exactCheck : e.gate y = .standard none)
    (cert : Reduction p (e.claim L I y)) (abort : ℝ) (observe : Plan .standard → ℝ) :
    e.publish L I abort y observe = observe p := by
  rw [publish,chosen]
  simp only [exactCheck,Gate.release,Plan.release,cert.pass,ite_true]

end Ironwood.Privacy.RS.Concrete
