import Rust.Eliminate

/-! Clearing below a unit pivot preserves the solution set, including
the right hand side, which is the last entry of each augmented equation. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Gauss
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.terminal
set_option maxHeartbeats 1100000

variable {n : ℕ}

def coeff (line : Line) (i : Fin n) : F128 := line.val[i.val]?.getD 0

def eval (a x : Fin n → F128) := ∑ i, a i * x i

def zeroBefore (j : ℕ) (a : Fin n → F128) := ∀ i, i.val < j → a i = 0

def Free (n j : ℕ) (line : Line) :=
  line.val.length = n ∧ zeroBefore j (coeff (n := n) line)

theorem of_coeff {line : Line} (size : line.val.length = n) :
    line.val = List.ofFn (coeff (n := n) line) := by
  apply List.ext_getElem (by simp [size])
  intro i hi hj
  simp [coeff,List.getElem?_eq_getElem hi]

theorem coeff_of {line : Line} {a : Fin n → F128} (data : line.val = List.ofFn a) :
    coeff (n := n) line = a := by
  funext i
  simp [coeff,data]

private theorem eliminate_one {line pivot : Line} {j : Usize} {i : Fin n} (index : i.val = j.val)
    (free : Free n j.val line) (ready : Free n j.val pivot) (one : coeff pivot i = 1)
    {c : PrecompR} (mul : Native.Multiplier (coeff line i) c) :
    eliminate_loop1_loop0 pivot line c j ⦃ out =>
      Free n (j.val+1) out ∧ ∀ x : Fin n → F128, eval (coeff pivot) x = 0 →
        eval (coeff out) x = eval (coeff line) x ⦄ := by
  have lt : j.val < n := index ▸ i.isLt
  apply spec_mono (cancel (of_coeff free.1) (of_coeff ready.1) j lt ready.2 mul)
  intro out data
  have eq := coeff_of data
  refine ⟨⟨by rw [data,List.length_ofFn],?_⟩,?_⟩
  · intro k hk
    simp only [eq]
    by_cases hit : k = i
    · subst k
      rw [one,mul_one,CharTwo.add_self_eq_zero]
    have earlier : k.val < j.val := by
      have := mt Fin.ext hit
      omega
    rw [free.2 k earlier,ready.2 k earlier,mul_zero,add_zero]
  intro x solved
  rw [eq]
  unfold eval at *
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,solved,mul_zero,add_zero]

theorem below {pivot : Line} {j : Usize} {i : Fin n} (index : i.val = j.val)
    (ready : Free n j.val pivot) (one : coeff pivot i = 1)
    (rest : Matrix) (free : ∀ k (hk : k < rest.val.length), Free n j.val rest.val[k]) :
    eliminate_loop1 j rest pivot 0#usize ⦃ out =>
      out.val.length = rest.val.length ∧ ∀ k (hk : k < out.val.length),
        Free n (j.val+1) out.val[k] ∧
        ∀ x : Fin n → F128, eval (coeff pivot) x = 0 →
          ∀ h : k < rest.val.length, eval (coeff out.val[k]) x = eval (coeff rest.val[k]) x ⦄ := by
  unfold eliminate_loop1
  apply loop.spec_decr_nat (fun q => rest.val.length - q.2.val)
    (fun q => q.2.val ≤ rest.val.length ∧ q.1.val.length = rest.val.length ∧
      ∀ k (hk : k < q.1.val.length) (h : k < rest.val.length),
        if k < q.2.val then Free n (j.val+1) q.1.val[k] ∧
          ∀ x : Fin n → F128, eval (coeff pivot) x = 0 →
            eval (coeff q.1.val[k]) x = eval (coeff rest.val[k]) x
        else q.1.val[k] = rest.val[k])
  · rintro ⟨v,r⟩ ⟨le,size,inv⟩
    dsimp only at *
    simp only [eliminate_loop1.body]
    split
    · have lt : r.val < v.val.length := by scalar_tac
      have orig := inv r.val lt (by omega)
      rw [ite_eq_right (Nat.lt_irrefl _)] at orig
      step as ⟨line,back,get,hback⟩
      have same := get.trans orig
      have old : Free n j.val line := same.symm ▸ free r.val (by omega)
      have bound : j.val < line.val.length := by rw [old.1,← index]; exact i.isLt
      step as ⟨y,hy⟩
      have value : y = coeff line i := by simp [hy,coeff,index,List.getElem?_eq_getElem bound]
      rw [value]
      apply spec_bind (Native.precompute _)
      intro c mul
      apply spec_bind (eliminate_one index old ready one mul)
      rintro updated ⟨good,equiv⟩
      step as ⟨r',inc⟩
      refine ⟨by omega,by simp [hback,size],?_,by omega⟩
      rw [inc,hback,Slice.set_val_eq]
      intro k hk h
      by_cases hit : r.val = k
      · subst k
        rw [List.getElem_set_self,ite_eq_left (by omega)]
        exact ⟨good,by rw [← same]; exact equiv⟩
      simp only [List.getElem_set_ne hit,show k < r.val+1 ↔ k < r.val by omega]
      exact inv k (by omega) h
    · have endAt : r.val = rest.val.length := by scalar_tac
      apply (spec_ok _).mpr
      refine ⟨size,?_⟩
      intro k hk
      have h := inv k hk (by omega)
      rw [ite_eq_left (by omega)] at h
      exact ⟨h.1,fun x solved _ => h.2 x solved⟩
  · simp

end Ironwood.Verifier.Rust.Gauss
