import Rust.PolyProduct

/-! Dual coordinates for the product modulo X^64 + X^4 + X^3 + X + 1.
The top coefficient of a reduced monomial gives a Hankel matrix.
Decoding one coordinate is pairing against one shift of this sequence. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Finset epoch_joinsplit.field.gf128
set_option maxHeartbeats 900000
set_option maxRecDepth 4400

def moment (k : ℕ) : F128 :=
  if k < 64 then if k = 63 then 1 else 0
  else moment (k-64) + moment (k-63) + moment (k-61) + moment (k-60)
termination_by k

theorem sequence : Recurs moment := by
  intro i
  rw [moment,ite_eq_right (by omega)]
  simp [show i+64-63 = i+1 by omega,show i+64-61 = i+3 by omega,show i+64-60 = i+4 by omega]

private theorem start {i : ℕ} (lt : i < 67) :
    moment i = if i = 63 then 1 else 0 := by
  by_cases s : i < 64
  · rw [moment,ite_eq_left s]
  rw [moment,ite_eq_right s,ite_eq_right (by omega)]
  have zero (j : ℕ) (h : j < 7) : moment j = 0 := by
    rw [moment,ite_eq_left (by omega),ite_eq_right (by omega)]
  rw [zero _ (by omega),zero _ (by omega),zero _ (by omega),zero _ (by omega)]
  simp

private theorem short {k : ℕ} (lt : k < 127) :
    moment k = (if k = 63 then 1 else 0) + (if k = 123 then 1 else 0) +
      (if k = 124 then 1 else 0) + (if k = 126 then 1 else 0) := by
  by_cases s : k < 64
  · rw [start (by omega)]
    simp only [ite_eq_right (by omega : k ≠ 123),ite_eq_right (by omega : k ≠ 124),
      ite_eq_right (by omega : k ≠ 126),add_zero]
  rw [moment,ite_eq_right s,start (by omega),start (by omega),start (by omega),start (by omega)]
  simp only [ite_eq_right (by omega : k-64 ≠ 63),ite_eq_right (by omega : k ≠ 63),
    show k-63 = 63 ↔ k = 126 by omega,show k-61 = 63 ↔ k = 124 by omega,
    show k-60 = 63 ↔ k = 123 by omega]
  abel

def dualAt (p : Coeff) (i : ℕ) := dot (fun j => moment (i+j)) p 64

private theorem select (p : Coeff) (i k : ℕ) (lo : i ≤ k) :
    (∑ j ∈ range 64, p j * (if i+j = k then 1 else 0)) =
      if k-i < 64 then p (k-i) else 0 := by
  simp only [mul_ite,mul_one,mul_zero,show ∀ j, i+j = k ↔ j = k-i by intro j; omega]
  simp only [sum_ite_eq',mem_range]

theorem corners (p : Coeff) (i : ℕ) (lt : i < 64) :
    dualAt p i = p (63-i) + (if 60 ≤ i then p (123-i) else 0) +
      (if 61 ≤ i then p (124-i) else 0) + (if 63 ≤ i then p (126-i) else 0) := by
  unfold dualAt dot
  have eq (j : ℕ) (h : j ∈ range 64) := short (k := i+j) (by rw [mem_range] at h; omega)
  rw [sum_congr rfl (fun j h => congrArg (p j * ·) (eq j h))]
  simp only [mul_add,sum_add_distrib]
  rw [select _ _ _ (by omega),select _ _ _ (by omega),select _ _ _ (by omega),
    select _ _ _ (by omega),ite_eq_left (by omega)]
  simp only [show 123-i < 64 ↔ 60 ≤ i by omega,show 124-i < 64 ↔ 61 ≤ i by omega,
    show 126-i < 64 ↔ 63 ≤ i by omega]

theorem extendsUnique (a b : Coeff) (ha : Recurs a) (hb : Recurs b)
    (agree : ∀ i, i < 64 → a i = b i) : a = b := by
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases lt : i < 64
    · exact agree i lt
    rw [show i = i-64+64 by omega,ha,hb,ih _ (by omega),ih _ (by omega),
      ih _ (by omega),ih _ (by omega)]

theorem dual_recurs (p : Coeff) : Recurs (dualAt p) := by
  intro i
  simp only [dualAt,dot,← sum_add_distrib,← mul_add]
  refine sum_congr rfl fun j _ => ?_
  rw [show i+64+j = i+j+64 by omega,sequence]
  simp only [show ∀ k, i+k+j = i+j+k by intro k; omega]

end Ironwood.Verifier.Rust.Native.Convolution
