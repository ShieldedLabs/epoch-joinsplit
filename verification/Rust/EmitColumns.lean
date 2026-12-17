import Rust.Digit

/-! The second pass writes the four subset sums of each digit. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Columns
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.evaluate
open Convolution (get Input Coeff Reads)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

abbrev Buckets := Std.Array Digit 32#usize

def Stores (b : Buckets) (v : Coeff) (start : ℕ := 0) :=
  ∀ c (hc : c < b.val.length), start ≤ c → ∀ k, k < 4 → column b.val[c] 4 k = v (4*c+k)

private theorem last (b : Digit) : column b 1 0 = lookup b.val 1 := by
  simp [column,sum_range_succ]

theorem emit {b : Buckets} {v : Coeff} (data : Stores b v) (out : Input) :
    columns_loop1 b out 0#usize ⦃ a => Reads a.val 128 v ⦄ := by
  unfold columns_loop1
  apply loop.spec_decr_nat (fun s => 32 - s.2.2.val)
    (fun s => s.2.2.val ≤ 32 ∧ Stores s.1 v s.2.2.val ∧
      ∀ j, j < 4*s.2.2.val → lookup s.2.1.val j = v j)
  · rintro ⟨t,a,c⟩ ⟨le,stored,done⟩
    dsimp only at le stored done
    simp only [columns_loop1.body]
    split
    · step as ⟨d,back,hd,hback⟩
      have bits : ∀ k, k < 4 → column d 4 k = v (4*c.val+k) := by
        rw [hd]; exact stored c.val _ le_rfl
      apply spec_bind (fold d 8#usize 3 rfl (by decide))
      rintro ⟨x3,b1⟩ ⟨h3,m3⟩
      step as ⟨i,hi⟩
      step as ⟨j3,hj3⟩
      step as ⟨a3,ha3⟩
      apply spec_bind (fold b1 4#usize 2 rfl (by decide))
      rintro ⟨x2,b2⟩ ⟨h2,m2⟩
      step as ⟨j2,hj2⟩
      step as ⟨a2,ha2⟩
      apply spec_bind (fold b2 2#usize 1 rfl (by decide))
      rintro ⟨x1,b3⟩ ⟨h1,m1⟩
      step as ⟨j1,hj1⟩
      step as ⟨a1,ha1⟩
      step as ⟨x0,h0⟩
      step as ⟨a0,ha0⟩
      step as ⟨n,hn⟩
      refine ⟨by scalar_tac,?_,?_,by scalar_tac⟩
      · intro j hj gt
        simp only [hback,Array.set_val_eq]
        rw [List.getElem_set_ne (by omega)]
        exact stored j _ (by omega)
      intro j hj
      have x3v : x3 = v j3.val := h3.trans ((bits 3 (by decide)).trans (congrArg v (by omega)))
      have x2v : x2 = v j2.val := h2.trans ((m3 2 (by decide)).trans
        ((bits 2 (by decide)).trans (congrArg v (by omega))))
      have x1v : x1 = v j1.val := h1.trans ((m2 1 (by decide)).trans ((m3 1 (by decide)).trans
        ((bits 1 (by decide)).trans (congrArg v (by omega)))))
      have x0v : x0 = v i.val := by
        rw [h0,← get]
        exact (last b3).symm.trans ((m1 0 (by decide)).trans ((m2 0 (by decide)).trans
          ((m3 0 (by decide)).trans ((bits 0 (by decide)).trans (congrArg v (by omega))))))
      rw [get (by scalar_tac)]
      simp only [ha0,ha1,ha2,ha3,Array.set_val_eq,List.getElem_set,x0v,x1v,x2v,x3v]
      split_ifs with h h' h'' h'''
      · rw [h]
      · rw [h']
      · rw [h'']
      · rw [h''']
      · exact (get _).symm.trans (done j (by omega))
    · rw [spec_ok]
      exact ⟨by simp,fun j hj => (get hj).symm.trans (done j (by scalar_tac))⟩
  · exact ⟨by scalar_tac,data,fun j hj => by scalar_tac⟩

end Ironwood.Verifier.Rust.Native.Columns
