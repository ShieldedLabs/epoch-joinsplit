import Privacy.RSBlocks
import Privacy.RSEndToEnd

/-! Reconstruct the announcement from the actual two coefficients per
fold, the retired evaluations, and the terminal pairing. The accepted
sender has no branch on an abstract full-rank oracle. -/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete
open Drift.Core Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Fields := F × Coordinates

/-- The two sent coefficients give the other two terms of the target
update. Include the OOD and link contributions after this fold. -/
structure Round where
  r : F
  nonzero : r ≠ 0
  constant : Coordinates → F
  quadratic : Coordinates → F
  retire : Coordinates → F

namespace Round
variable (g : Round) (y : Coordinates)

def advance (t : F) :=
  g.constant y + g.r * (t + g.quadratic y + g.r * g.quadratic y) + g.retire y

def reverse (z : F) :=
  ((z - g.retire y - g.constant y) / g.r - g.r * g.quadratic y) - g.quadratic y

theorem undo (t : F) : g.reverse y (g.advance y t) = t := by
  unfold advance reverse
  rw [add_sub_cancel_right,add_sub_cancel_left,mul_div_cancel_left₀ _ g.nonzero,
      add_sub_cancel_right,add_sub_cancel_right]
end Round

def Plan.announcement (p : Plan) (w : Word) : F := (p.view w).1

/-- What a reduced rank check must certify on this very plan.
The blocks use the plan's mask addresses, encoders and opened sets.
Only the field coordinates change. Work with differences throughout,
so the public bridge target cancels. -/
structure Certificate {Y : Type} [AddCommGroup Y] [Module F Y]
    (t : Tape Y) (mask : Word → F) (c : Claim) where
  blocks : Blocks t
  reduced : ∀ i, blocks.Reduced i
  alpha : F
  nonzero : alpha ≠ 0
  rounds : Fin 13 → Round
  pairing : Word → Fin 14 → F
  terminal : Coordinates → F
  start : ∀ x, c.form x = 0 → ∀ r,
    let w := x + t.scatter r
    pairing w 0 = alpha * mask w
  step : ∀ w i, pairing w (Fin.succ i) =
    (rounds i).advance (blocks.view w) (pairing w i.castSucc)
  finish : ∀ w, pairing w (Fin.last 13) = terminal (blocks.view w)
  expand : Fields → Y
  fields : ∀ w, expand (mask w,blocks.view w) = t.view w

namespace Certificate
variable {Y : Type} [AddCommGroup Y] [Module F Y]
  {t : Tape Y} {mask : Word → F} {c : Claim} (s : Certificate t mask c)

def back (s : Certificate t mask c) (y : Coordinates) : (n : ℕ) → n ≤ 13 → F → F
  | 0,_,z => z
  | i+1,h,z => s.back y i (by omega) ((s.rounds ⟨i,h⟩).reverse y z)

theorem restore (w : Word) (n : ℕ) (h : n ≤ 13) :
    s.back (s.blocks.view w) n h (s.pairing w ⟨n,by omega⟩) = s.pairing w 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change s.back _ _ _ (s.pairing w (Fin.succ ⟨i,h⟩)) = _
    rw [back,s.step,Round.undo]
    exact ih (by omega)

def decode (y : Coordinates) : Y :=
  s.expand (s.back y 13 le_rfl (s.terminal y) / s.alpha,y)

theorem replay (x : Word) (hx : c.form x = 0) (r : Masks) :
    let w := x + t.scatter r
    s.decode (s.blocks.view w) = t.view w := by
  let w := x + t.scatter r
  have h : s.pairing w 0 = s.alpha * mask w := s.start x hx r
  change s.decode (s.blocks.view w) = t.view w
  rw [decode,← s.finish]
  erw [s.restore w 13 le_rfl,h,mul_div_cancel_left₀ _ s.nonzero,s.fields]

end Certificate

abbrev Reduction (p : Plan) (c : Claim) := Certificate p.tape p.announcement c

namespace Reduction
variable {p : Plan} {c : Claim} (s : Reduction p c)
include s

/-- The same lift gives a match for each displacement and, at zero,
a direction invisible in every field that moves all hidden leaves. -/
theorem pass : p.pass c := by
  have lift (x : Word) (hx : c.form x = 0) :
      ∃ r, p.view (scatter r) = p.view x ∧ Blocks.Moved p.tape 14 r := by
    obtain ⟨r,same,moved⟩ := s.blocks.fill s.reduced (s.blocks.view x)
    have a := s.replay 0 (map_zero _) r
    have b := s.replay x hx 0
    simp only [zero_add,same] at a
    simp only [map_zero,add_zero] at b
    exact ⟨r,a.symm.trans b,moved⟩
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
theorem PublicTape.publish_reduced (e : PublicTape) (L : Layout) (I : Circuit)
    (y : Bridge.Seeds) {p : Plan} (chosen : e.outer y = some p) (exactCheck : e.solver y = none)
    (cert : Reduction p (e.claim L I y)) (abort : ℝ) (observe : Plan → ℝ) :
    e.publish L I abort y observe = observe p := by
  rw [publish,chosen]
  simp only [exactCheck,Plan.release,cert.pass,ite_true]

end Ironwood.Privacy.RS.Concrete
