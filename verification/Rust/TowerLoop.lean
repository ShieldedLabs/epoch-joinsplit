import Rust.TowerInput

/-! Recombine three transposed products in the quadratic extension.
The last shift reads the next term of the same recurrence. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.algebra
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800

def blend (x y z : Coeff) (i : ℕ) := z i + x i + y i + y (i+1)

private theorem shift {b : Poly} {y : Coeff} (data : Reads b.val 64 y) (recurs : Recurs y)
    (i : Usize) (lt : i.val < 64) :
    (if i < 63#usize then do
      let j ← i + 1#usize
      Array.index_usize b j
    else do
      let u ← Array.index_usize b 0#usize
      let v ← Array.index_usize b 1#usize
      let uv ← F128.xor u v
      let w ← Array.index_usize b 3#usize
      let uvw ← F128.xor uv w
      let t ← Array.index_usize b 4#usize
      F128.xor uvw t) ⦃ r => r = y (i.val+1) ⦄ := by
  split
  · step as ⟨j,hj⟩
    step as ⟨v,hv⟩
    rw [hv,data.2,hj]
  · step as ⟨u,hu⟩
    step as ⟨v,hv⟩
    rw [xor_eq,bind_ok]
    step as ⟨w,hw⟩
    rw [xor_eq,bind_ok]
    step as ⟨t,ht⟩
    rw [xor_eq,spec_ok,hu,hv,hw,ht,data.2,data.2,data.2,data.2,
      show i.val+1 = 0+64 by scalar_tac,recurs]

theorem joinProducts {a b c : Poly} {x y z : Coeff} (hx : Reads a.val 64 x)
    (hy : Reads b.val 64 y) (hz : Reads c.val 64 z) (recurs : Recurs y) (init : Input) :
    tower_poly_mul_adj_loop a b c init 0#usize ⦃ t => Parts t (x+y) (blend x y z) ⦄ := by
  unfold tower_poly_mul_adj_loop
  apply loop.spec_decr_nat (fun s => 64 - s.2.val)
    (fun s => s.2.val ≤ 64 ∧ ∀ j, j < s.2.val →
      lookup s.1.val j = x j + y j ∧ lookup s.1.val (64+j) = blend x y z j)
  · rintro ⟨out,i⟩ ⟨bound,data⟩
    dsimp only at bound data
    simp only [tower_poly_mul_adj_loop.body]
    split
    · step as ⟨u,hu⟩
      step as ⟨v,hv⟩
      rw [xor_eq,bind_ok]
      step as ⟨lo,hlo⟩
      step as ⟨w,hw⟩
      rw [xor_eq,bind_ok,xor_eq,bind_ok]
      apply spec_bind (shift hy recurs i (by scalar_tac))
      intro next hn
      rw [xor_eq,bind_ok]
      step as ⟨k,hk⟩
      step as ⟨both,hboth⟩
      step as ⟨succ,hs⟩
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      intro j hj
      rw [get (by scalar_tac),get (by scalar_tac)]
      simp only [hboth,hlo,Array.set_val_eq,List.getElem_set,hk,hu,hv,hw,hx.2,hy.2,hz.2,hn]
      by_cases eq : i.val = j
      · subst j
        simp [blend]
      · obtain ⟨l,r⟩ := data j (by scalar_tac)
        rw [get (by scalar_tac)] at l r
        simp only [ite_eq_right (show 64+i.val ≠ j by scalar_tac),
          ite_eq_right (show 64+i.val ≠ 64+j by scalar_tac),ite_eq_right eq,
          ite_eq_right (show i.val ≠ 64+j by scalar_tac),l,r,and_self]
    · rw [spec_ok]
      intro j hj
      exact data j (by scalar_tac)
  · exact ⟨by scalar_tac,fun j hj => by scalar_tac⟩

theorem products {h : Input} {e : EncodedOmega} {a b p q : Coeff}
    (coeffs : Parts h a b) (pre : Prepared e p q) (recurs : Recurs q) :
    tower_poly_mul_adj h e ⦃ t => Parts t (response a p + response b q)
      (blend (response a p) (response b q) (response (a+b) (p+q))) ⦄ := by
  unfold tower_poly_mul_adj
  apply spec_bind (first coeffs)
  intro s hs
  apply spec_bind (unpack hs)
  rintro _ ⟨u,rfl,hu⟩
  simp only [core.result.Result.unwrap,bind_ok]
  apply spec_bind (second coeffs)
  intro t ht
  apply spec_bind (unpack ht)
  rintro _ ⟨v,rfl,hv⟩
  simp only [bind_ok]
  apply spec_bind (combineInputs hu hv)
  intro m hm
  apply spec_bind (transposed hu pre.1)
  intro x hx
  apply spec_bind (decode x)
  intro lo hlo
  apply spec_bind (transposed hv pre.2.1)
  intro y hy
  apply spec_bind (decode y)
  intro hi hhi
  apply spec_bind (transposed hm pre.2.2)
  intro z hz
  apply spec_bind (decode z)
  intro mid hmid
  unfold Encodes at hx hy hz
  rw [hx] at hlo
  rw [hy] at hhi
  rw [hz] at hmid
  simp only [F128.ZERO,bind_ok]
  exact joinProducts hlo hhi hmid (responds _ recurs) _

end Ironwood.Verifier.Rust.Native.Convolution
