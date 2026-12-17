module
public import Ironwood.Outer.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Integer certificates for a single folding stage. The dimension index n
always counts folds remaining *after* the draw. Zero denotes the final fold.
All numerical checks are over naturals. Only the transfer lemmas use reals. -/
@[expose] public section
namespace Ironwood.Outer
open DriftLab Binary Folding Coding

structure Schedule where
  shape : Shape
  -- Sample queries distinct positions out of 2^logN. Agreement must exceed cutoff.
  (logN queries cutoff : ℕ)
  -- width and pathBits enter the soundness bounds.
  width : ℕ+
  pathBits : ℕ

namespace Schedule
variable (s : Schedule)

def Q : ℕ := 2^128
def positions := 2^s.logN
/-- Price whole candidate tables. A scalar certificate can use the
generic projection lemma if it fits with one bit to spare. -/
def lifted := 2^s.pathBits
def scalar := 2^(s.pathBits-1)

/-- Round the slope denominator calculation up to a whole number. -/
def ramp := (s.positions - s.cutoff + s.width.val - 1) / s.width.val

/-- Allowed colliding candidate pairs. Each dimension gets 1/(32 Q)
of the failure budget. We use the floor directly, with no fitted constants. -/
def pairs (n : ℕ) :=
  Q^(s.shape.depth-n) * (s.lifted * (s.lifted-1) / 2) *
    (n+s.shape.m)^s.shape.anchors * (32*Q) / Q^s.shape.anchors

/-- All three bounds follow from the same pair count. The square-root
term matters most at the last fold where no fresh equations are mixed. -/
def pool (n : ℕ) :=
  min (Q*s.lifted) (min (Q+s.pairs n) ((Q + Nat.sqrt (Q^2 + 8*Q*s.pairs n)) / 2))

/-- Integer version of the fresh-point inequality in Budget.probe. -/
def enough (n z : ℕ) : Prop :=
  128 * ((n+s.shape.m)^z * (s.pool n)^3) ≤ 3*s.ramp*(s.ramp-1)*Q^z

instance (n z : ℕ) : Decidable (s.enough n z) := by unfold enough; infer_instance

/-- No code-specific assumptions occur in this certificate. The ramp and
interior mixing share the tag budget. The exit pays only for the ramp. -/
structure Valid : Prop where
  bits : 0 < s.pathBits
  column : 0 < s.shape.m
  short : 2*s.positions ≤ Q
  levels : s.shape.depth + 1 ≤ 32
  unique : s.pairs s.shape.depth = 0
  six : 6 ≤ s.ramp
  width : s.positions - s.cutoff ≤ s.ramp * s.width.val
  tag : s.ramp ≤ 2^s.shape.workBits
  points : ∀ n : Fin s.shape.depth, 0 < s.shape.fresh n
  fresh : ∀ n : Fin s.shape.depth, s.enough n (s.shape.fresh n)
  interior : ∀ n : Fin s.shape.depth, n.val ≠ 0 →
    s.pool n ≤ (2^s.shape.workBits - s.ramp)*Q

noncomputable section

theorem pair_budget (n : ℕ) :
    (Q : ℝ)^(s.shape.depth-n) * s.lifted.choose 2 *
      (((n : ℝ) + s.shape.m) / Q)^s.shape.anchors ≤
        (s.pairs n + 1 : ℝ) / (32 * Q) := by
  rw [Nat.choose_two_right, div_pow, ← mul_div_assoc, div_le_div_iff₀
    (by unfold Q; positivity) (by unfold Q; positivity)]
  let numerator := Q^(s.shape.depth-n) * (s.lifted * (s.lifted-1) / 2) *
    (n+s.shape.m)^s.shape.anchors * (32*Q)
  have le : numerator ≤ (s.pairs n + 1) * Q^s.shape.anchors := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ numerator (by unfold Q; positivity)).le
  simpa only [numerator,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr le

variable {s} (ok : s.Valid)
include ok

theorem Valid.fresh_budget {n : ℕ} (hn : n < s.shape.depth) :
    128 * ((((n : ℝ) + s.shape.m) / Q)^s.shape.fresh n * (s.pool n : ℝ)^3)
      ≤ 3 * s.ramp * (s.ramp - 1 : ℝ) := by
  rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by unfold Q; positivity)]
  have one : 1 ≤ s.ramp := le_trans (by decide : 1 ≤ 6) ok.six
  have h := (Nat.cast_le (α := ℝ)).mpr (ok.fresh ⟨n,hn⟩)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub one,
    Nat.cast_one] using h

theorem Valid.tag_budget {n : ℕ} (hn : n < s.shape.depth) :
    (s.ramp : ℝ) + (if n = 0 then 0 else (s.pool n : ℝ) / Q) ≤ 2^s.shape.workBits := by
  split
  · rw [add_zero]
    exact_mod_cast ok.tag
  · rename_i ne
    rw [add_comm,← le_sub_iff_add_le]
    apply (div_le_iff₀ (by unfold Q; positivity : (0:ℝ) < Q)).mpr
    have bound := Nat.cast_le (α := ℝ) |>.mpr (ok.interior ⟨n,hn⟩ ne)
    rw [Nat.cast_mul,Nat.cast_sub ok.tag,Nat.cast_pow,Nat.cast_ofNat] at bound
    exact bound

end
end Schedule
end Ironwood.Outer
