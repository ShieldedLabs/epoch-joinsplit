import Rust.Karatsuba

/-! Reduction preserves every linear functional whose weights obey
the defining polynomial. This also covers the dual functionals used
in the adjoint multiplication. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.algebra
set_option maxHeartbeats 1000000
set_option maxRecDepth 5200

abbrev Wide := Std.Array F128 128#usize
abbrev Poly := Std.Array F128 64#usize

def Recurs (w : Coeff) : Prop :=
  ∀ i, w (i+64) = w i + w (i+1) + w (i+3) + w (i+4)

def dot (w v : Coeff) (n : ℕ) := ∑ i ∈ range n, v i * w i

theorem get {xs : List F128} {i : ℕ} (h : i < xs.length) : lookup xs i = xs[i] := by
  simp only [lookup,List.getElem?_eq_getElem h,Option.getD_some]

theorem dot_set {N : Usize} (a : Std.Array F128 N) (v : F128) (w : Coeff) (n : ℕ)
    (i : Usize) (lt : i.val < n) (len : n ≤ N.val) :
    dot w (lookup (a.set i (a.val[i.val]'(by scalar_tac) + v)).val) n =
      dot w (lookup a.val) n + v * w i.val := by
  have single : v * w i.val = ∑ j ∈ range n, if i.val = j then v * w j else 0 := by
    simp [sum_ite_eq,lt]
  rw [dot,dot,single,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [get (by scalar_tac),get (by scalar_tac)]
  simp only [Array.set_val_eq,List.getElem_set]
  split <;> simp_all only [add_mul,add_zero]

theorem fold (w : Coeff) (recurs : Recurs w) (a : Wide) :
    poly64_mul_loop a 127#usize
      ⦃ s => dot w (lookup s.val) 64 = dot w (lookup a.val) 127 ⦄ := by
  unfold poly64_mul_loop
  apply loop.spec_decr_nat (fun s => s.2.val)
    (fun s => 64 ≤ s.2.val ∧ s.2.val ≤ 127 ∧
      dot w (lookup s.1.val) s.2.val = dot w (lookup a.val) 127)
  · rintro ⟨b,i⟩ ⟨lo,hi,eq⟩
    dsimp only at lo hi eq
    simp only [poly64_mul_loop.body]
    split
    · rename_i more
      step as ⟨k,hk⟩
      step as ⟨v,hv⟩
      step as ⟨l,hl⟩
      step as ⟨f,hf⟩
      rw [xor_eq,bind_ok]
      step as ⟨b1,h1⟩
      step as ⟨i3,h3⟩
      step as ⟨f2,hf2⟩
      rw [xor_eq,bind_ok]
      step as ⟨i4,h4⟩
      step as ⟨b2,h2⟩
      step as ⟨i5,h5⟩
      step as ⟨f4,hf4⟩
      rw [xor_eq,bind_ok]
      step as ⟨i6,h6⟩
      step as ⟨b3,hb3⟩
      step as ⟨i7,h7⟩
      step as ⟨f6,hf6⟩
      rw [xor_eq,bind_ok]
      step as ⟨i8,h8⟩
      step as ⟨b4,hb4⟩
      refine ⟨by scalar_tac,by scalar_tac,?_,by scalar_tac⟩
      have eq4 : i4 = i3 := UScalar.eq_of_val_eq (by omega)
      have eq6 : i6 = i5 := UScalar.eq_of_val_eq (by omega)
      have eq8 : i8 = i7 := UScalar.eq_of_val_eq (by omega)
      rw [hb4,eq8,hf6,dot_set _ _ _ _ _ (by scalar_tac) (by scalar_tac),
        hb3,eq6,hf4,dot_set _ _ _ _ _ (by scalar_tac) (by scalar_tac),
        h2,eq4,hf2,dot_set _ _ _ _ _ (by scalar_tac) (by scalar_tac),
        h1,hf,dot_set _ _ _ _ _ (by scalar_tac) (by scalar_tac),h7,h5,h3,← eq]
      have weight := recurs l.val
      rw [show l.val+64 = k.val by scalar_tac] at weight
      rw [show i.val = k.val+1 by scalar_tac,dot,dot,sum_range_succ,
        get (by scalar_tac),← hv,weight]
      ring
    · simp only [spec_ok]
      rwa [show i.val = 64 by scalar_tac] at eq
  · exact ⟨by scalar_tac,by scalar_tac,rfl⟩

end Ironwood.Verifier.Rust.Native.Convolution
