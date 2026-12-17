import Rust.TowerLoop
import Rust.TraceDual

/-! Identify the two halves of the transposed product with the
adjoint of multiplication in the production trace basis. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.algebra
open Ironwood.Inner DriftLab Ironwood.Verifier.Arithmetic
open Ironwood.Inner.Dual (x y)
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private theorem polynomial : x^64 = 1 + x + x^3 + x^4 := by
  have bits : 27 = (1 ^^^ (1 <<< 1) ^^^ (1 <<< 3) ^^^ (1 <<< 4) : ℕ) := by decide
  rw [Dual.x,← map_pow,← modulus,bits,eval_xor,eval_xor,eval_xor,eval_shift,eval_shift,
    eval_shift,show evalWord 1 = 1 by simp [evalWord]]
  simp

variable (L : F128 →+ F128)

def images (s : F128) (i : ℕ) := L (x^i*s)

theorem image_recurs (s : F128) : Recurs (images L s) := by
  intro i
  simp only [images,pow_add,polynomial,pow_one,mul_add,add_mul,mul_one,map_add]

private theorem base (i : Fin 64) : gf128TraceBasis.basis (i.castAdd 64) = x^i.val := by
  rw [basis_power,Fin.val_castAdd,Nat.mod_eq_of_lt i.isLt,Nat.div_eq_of_lt i.isLt]
  simp [Dual.x]

private theorem top (i : Fin 64) : gf128TraceBasis.basis (Fin.natAdd 64 i) = x^i.val*y := by
  rw [basis_power,Fin.val_natAdd,show (64+i.val)%64 = i.val by omega,
    show (64+i.val)/64 = 1 by omega]
  simp [Dual.x,Dual.y]

theorem prepare_map {omega : Input}
    (data : omega.val = List.ofFn fun i => L (gf128TraceBasis.basis i)) :
    encode_omega omega ⦃ e => Prepared e (images L 1) (images L y) ⦄ := by
  apply prepare _ (image_recurs _ _) (image_recurs _ _)
  intro i hi
  let j : Fin 64 := ⟨i,hi⟩
  rw [get (by scalar_tac),get (by scalar_tac)]
  simp only [data,List.getElem_ofFn,images,mul_one]
  exact ⟨congrArg L (base j),congrArg L (top j)⟩

variable {v : Profiles.Vec F128} {a b : Coeff}

def PartsFor (v : Profiles.Vec F128) (a b : Coeff) :=
  ∀ i : Fin 64, v (i.castAdd 64) = a i.val ∧ v (Fin.natAdd 64 i) = b i.val

private theorem split_sum (data : PartsFor v a b) (i : Fin 128) :
    Profiles.adjoint gf128TraceBasis L v i =
      (∑ j ∈ range 64, a j * L (gf128TraceBasis.basis i * x^j)) +
      (∑ j ∈ range 64, b j * L (gf128TraceBasis.basis i * (x^j*y))) := by
  rw [Profiles.adjoint,Fin.sum_univ_add (a := 64) (b := 64),← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => by rw [base,(data j).1])
    (sum_congr rfl fun j _ => by rw [top,(data j).2])

private theorem adjointParts (data : PartsFor v a b) :
    PartsFor (Profiles.adjoint gf128TraceBasis L v)
      (response a (images L 1) + response b (images L y))
      (blend (response a (images L 1)) (response b (images L y))
        (response (a+b) (images L 1 + images L y))) := by
  intro i
  constructor
  · rw [split_sum L data,base]
    simp only [response,Pi.add_apply,images,pow_add,mul_one,mul_assoc]
  rw [split_sum L data,top]
  simp only [blend,response,Pi.add_apply,images,← sum_add_distrib,mul_one]
  refine sum_congr rfl fun j _ => ?_
  have low : x^i.val*y*x^j = x^(i.val+j)*y := by rw [pow_add]; ring
  have high : x^i.val*y*(x^j*y) = x^(i.val+j) + x^(i.val+1+j)*y := by
    have quad : y^2 = 1+x*y := quadratic_relation
    rw [show x^i.val*y*(x^j*y) = x^(i.val+j)*y^2 by rw [pow_add]; ring,quad]
    simp only [pow_add,pow_one]
    ring
  rw [low,high,map_add]
  have cancel (m n r s t : F128) :
      m*s + n*(r+t) = (m+n)*(r+s)+m*r+n*s+n*t := by
    rw [show (m+n)*(r+s)+m*r+n*s+n*t =
        m*s+n*(r+t)+(m*r+m*r)+(n*s+n*s) by ring]
    simp [CharTwo.add_self_eq_zero]
  exact cancel _ _ _ _ _

theorem adjoint {h : Input} {e : EncodedOmega} (data : h.val = List.ofFn v)
    (pre : Prepared e (images L 1) (images L y)) :
    tower_poly_mul_adj h e ⦃ t => t.val = List.ofFn (Profiles.adjoint gf128TraceBasis L v) ⦄ := by
  let a := lookup h.val
  let b := upper 64 a
  have source : Parts h a b := fun _ _ => ⟨rfl,rfl⟩
  have shape : PartsFor v a b := by
    intro i
    unfold b upper a
    rw [get (by scalar_tac),get (by scalar_tac)]
    simp only [data,List.getElem_ofFn]
    exact ⟨rfl,rfl⟩
  apply spec_mono (products source pre (image_recurs _ _))
  intro t result
  have eq := adjointParts L shape
  apply List.ext_getElem
  · simp
  intro k hk _
  rw [← get hk,List.getElem_ofFn]
  by_cases small : k < 64
  · exact (result k small).1.trans (eq ⟨k,small⟩).1.symm
  let j : Fin 64 := ⟨k-64,by scalar_tac⟩
  have id : 64+j.val = k := by dsimp [j]; omega
  have right := (result j.val j.isLt).2.trans (eq j).2.symm
  rw [id] at right
  exact right.trans (congrArg _ (Fin.ext id))

end Ironwood.Verifier.Rust.Native.Convolution
