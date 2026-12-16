import Circuit.PastaResidues
import Mathlib.Data.Nat.ModEq
import Spec.Recovery.Primitives

namespace Ironwood.R1CS.Circuit.PastaResidues

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

private theorem agreeOnLcm {x y acc : Nat} (ms : List Nat) (start : Nat.ModEq acc x y)
    (agree : ∀ m ∈ ms, Nat.ModEq m x y) : Nat.ModEq (ms.foldl Nat.lcm acc) x y := by
  induction ms generalizing acc with
  | nil => exact start
  | cons m ms ih =>
    exact ih (Nat.mod_lcm start (agree m (by simp))) (fun n hn => agree n (by simp [hn]))

/-- The integer contract of the tuned product leaves. The quotient is an
arbitrary private 255-bit value. Only the decoded leaf congruences and the
canonical remainder are needed to recover the unique division result. -/
theorem pairProductDivRem {a b q r : Nat} (ha : a < 2^255) (hb : b < 2^255)
    (hq : q < 2^255) (hr : r < pallas)
    (leaves : ∀ m ∈ leafModuli pairConfig, Nat.ModEq m (a*b) (q*pallas+r)) :
    q = a*b / pallas ∧ r = a*b % pallas := by
  have hpow : 2^510 = (2^255 : Nat) * 2^255 := by decide
  have hp : pallas < 2^255 := by decide
  have lhs : a*b < 2^510 := hpow ▸ Nat.mul_lt_mul_of_lt_of_le ha hb.le (by decide)
  have rhs : q*pallas+r < 2^510 := calc
    q*pallas+r < q*pallas+pallas := Nat.add_lt_add_left hr _
    _ = (q+1)*pallas := (Nat.succ_mul _ _).symm
    _ ≤ 2^255*pallas := Nat.mul_le_mul_right _ hq
    _ < 2^510 := hpow ▸ Nat.mul_lt_mul_of_pos_left hp (by decide)
  have eqn := (agreeOnLcm _ Nat.modEq_one leaves).eq_of_lt_of_lt
    (lhs.trans pairCover) (rhs.trans pairCover)
  rw [eqn, Nat.mul_comm q pallas, Nat.mul_add_div (by decide : 0 < pallas),
    Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

/-- The ordinary Euclidean quotient fits the private bus for canonical field
inputs and satisfies every leaf congruence. Gate-level witness construction
for the modular accumulators is a separate obligation. -/
theorem pairProductHonest (a b : RecoveryJoinSplit.Base) :
    a.val*b.val / pallas < 2^255 ∧
    ∀ m ∈ leafModuli pairConfig, Nat.ModEq m (a.val*b.val)
      ((a.val*b.val / pallas)*pallas+(a*b).val) := by
  constructor
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < pallas)).2
    exact Nat.mul_lt_mul_of_lt_of_le
      (a.isLt.trans (by decide : pallas < 2^255)) b.isLt.le (by decide)
  · intro m _
    change Nat.ModEq m (a.val*b.val) ((a.val*b.val / pallas)*pallas+(a.val*b.val)%pallas)
    rw [Nat.div_add_mod']

end Ironwood.R1CS.Circuit.PastaResidues
