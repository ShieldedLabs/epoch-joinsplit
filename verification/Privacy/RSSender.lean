import Privacy.RSBlocks

/-! Reconstruct the announcement from the actual two coefficients per
fold, the retired evaluations, and the terminal pairing. The accepted
sender has no branch on an abstract full-rank oracle. -/
noncomputable section
namespace Ironwood.Privacy.RS
open Drift.Core DriftLab Ironwood.Inner Ironwood.Composition Trees
open scoped Classical Bridge
set_option synthInstance.maxSize 4096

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

/-- Local algebra of the honest sender. The running values are the
successive pairings. Only the final one needs a public evaluation. -/
structure Sender (valid : Word → Prop) where
  tape : Tape Coordinates
  blocks : Blocks tape
  reduced : ∀ i, blocks.Reduced i
  mask : Word →ₗ[F] F
  alpha : F
  nonzero : alpha ≠ 0
  target : F
  rounds : Fin 13 → Round
  pairing : Word → Fin 14 → F
  terminal : Coordinates → F
  start : ∀ x, valid x → ∀ r, let w := x + tape.scatter r
                              pairing w 0 = target + alpha * mask w
  step : ∀ w i, pairing w (Fin.succ i) =
    (rounds i).advance (tape.view w) (pairing w i.castSucc)
  finish : ∀ w, pairing w (Fin.last 13) = terminal (tape.view w)

namespace Sender
variable {valid : Word → Prop} (s : Sender valid)

def back (s : Sender valid) (y : Coordinates) : (n : ℕ) → n ≤ 13 → F → F
  | 0,_,z => z
  | i+1,h,z => s.back y i (by omega) ((s.rounds ⟨i,h⟩).reverse y z)

theorem restore (w : Word) (n : ℕ) (h : n ≤ 13) :
    s.back (s.tape.view w) n h (s.pairing w ⟨n,by omega⟩) = s.pairing w 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change s.back _ _ _ (s.pairing w (Fin.succ ⟨i,h⟩)) = _
    rw [back,s.step,Round.undo]
    exact ih (by omega)

def decode (y : Coordinates) : Fields :=
  ((s.back y 13 le_rfl (s.terminal y) - s.target) / s.alpha,y)

theorem replay (x : Word) (hx : valid x) (r : Masks) :
    let w := x + s.tape.scatter r
    (s.mask w,s.tape.view w) = s.decode (s.tape.view w) := by
  let w := x + s.tape.scatter r
  have h : s.pairing w 0 = s.target + s.alpha * s.mask w := s.start x hx r
  change (s.mask w,s.tape.view w) = s.decode (s.tape.view w)
  unfold decode
  rw [← s.finish]
  erw [s.restore w 13 le_rfl,h,add_sub_cancel_left,mul_div_cancel_left₀ _ s.nonzero]

end Sender
end Ironwood.Privacy.RS
