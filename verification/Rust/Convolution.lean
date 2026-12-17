import Rust.Accumulator

/-! Karatsuba as an identity of coefficient vectors. All shifts are on
indices. An out-of-support coefficient is zero, including the spare
last accumulator in each product. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Finset epoch_joinsplit.field.gf128
set_option maxHeartbeats 850000

abbrev Coeff := ℕ → F128

def term (a b : Coeff) (k i j : ℕ) : F128 := if i+j = k then a i * b j else 0

def prodAt (n : ℕ) (a b : Coeff) (k : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, term a b k i j

def upper (n : ℕ) (a : Coeff) (i : ℕ) := a (n+i)
def halves (n : ℕ) (a : Coeff) (i : ℕ) := a i + upper n a i

def outside (n : ℕ) (a b : Coeff) (k : ℕ) :=
  if k < 2*n then prodAt n a b k else prodAt n (upper n a) (upper n b) (k-2*n)

def middle (n : ℕ) (a b : Coeff) (k : ℕ) :=
  prodAt n (halves n a) (halves n b) k +
    (prodAt n a b k + prodAt n (upper n a) (upper n b) k)

variable (n : ℕ) (a b : Coeff) (k : ℕ)

theorem beyond (lt : 2*n-1 ≤ k) : prodAt n a b k = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  rw [term,ite_eq_right (by rw [mem_range] at hi hj; omega)]

theorem cross : middle n a b k =
    prodAt n a (upper n b) k + prodAt n (upper n a) b k := by
  simp only [middle,prodAt,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [term,halves]
  split
  · rw [show ∀ x y u v : F128, (x+u)*(y+v)+(x*y+u*v) =
        x*v+u*y+(x*y+x*y)+(u*v+u*v) by intros; ring]
    simp [CharTwo.add_self_eq_zero]
  · simp

private theorem block (u v : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, term a b k (u+i) (v+j)) =
      if u+v ≤ k then prodAt n (upper u a) (upper v b) (k-(u+v)) else 0 := by
  split
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold term upper
    simp only [show (u+i+(v+j) = k) = (i+j = k-(u+v)) by apply propext; omega]
  · refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rw [term,ite_eq_right (by omega)]

theorem double :
    prodAt (2*n) a b k = outside n a b k +
      if n ≤ k ∧ k < 3*n then middle n a b (k-n) else 0 := by
  have zero : upper 0 = id := by funext f i; simp [upper]
  have lo := block n a b k 0 n
  have hi := block n a b k n 0
  have top := block n a b k n n
  simp only [Nat.zero_add,Nat.add_zero,zero,id_eq,← Nat.two_mul] at lo hi top
  unfold prodAt
  rw [Nat.two_mul,sum_range_add]
  simp only [sum_range_add _ n n,sum_add_distrib,lo,hi,top]
  change prodAt n a b k + _ + (_ + _) = _
  rw [outside,cross]
  by_cases s : k < n
  · simp [show k < 2*n by omega,show ¬ n ≤ k by omega,show ¬ 2*n ≤ k by omega]
  by_cases m : k < 2*n
  · simp only [ite_eq_left m,ite_eq_left (show n ≤ k by omega),
      ite_eq_right (show ¬2*n ≤ k by omega),ite_eq_left (show n ≤ k ∧ k < 3*n by omega)]
    abel
  rw [beyond n a b k (by omega)]
  simp only [ite_eq_right m,ite_eq_left (show n ≤ k by omega),ite_eq_left (show 2*n ≤ k by omega)]
  by_cases h : k < 3*n
  · rw [ite_eq_left (by omega)]
    abel
  · rw [ite_eq_right (by omega),beyond _ _ _ _ (by omega),beyond _ _ _ _ (by omega)]
    simp

end Ironwood.Verifier.Rust.Native.Convolution
