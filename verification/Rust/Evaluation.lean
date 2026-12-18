import Rust.Coordinates
import Ironwood.Verifier.Subspace

/-! Identify the native monomial vector with the normalized product
basis of the ordinary additive Reed–Solomon code. The table obligation
concerns one coordinate per layer, independently of the message. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.outer.encoder.domain
open Ironwood.Inner Ironwood.Outer Drift.Binary Monomials Ironwood.Verifier.Arithmetic
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

private theorem high_bit {d : ℕ} (b : Bits (d+1)) :
    (Drift.Coding.index _ b).val = (Drift.Coding.index d (b ∘ Fin.castSucc)).val +
      if b (Fin.last d) then 2^d else 0 := by
  change (∑ j : Fin (d+1), (finTwoEquiv.symm (b j)).val * 2^j.val) =
    (∑ j : Fin d, (finTwoEquiv.symm (b j.castSucc)).val * 2^j.val) + _
  rw [Fin.sum_univ_castSucc]
  congr 1
  cases b (Fin.last d) <;> simp <;> rfl

theorem Monomials.product (x : ℕ → GF64) {d : ℕ} (b : Bits d) :
    coeff x d (Drift.Coding.index _ b).val = ∏ j, if b j then x j.val else 1 := by
  induction d with
  | zero => simp [coeff]
  | succ d ih =>
    rw [high_bit,coeff,Fin.prod_univ_castSucc]
    have lo := (Drift.Coding.index d (b ∘ Fin.castSucc)).isLt
    have prev := ih (b ∘ Fin.castSucc)
    simp only [Function.comp_apply] at prev
    cases h : b (Fin.last d)
    · simpa [lo] using prev
    · simp only [ite_true,Nat.add_sub_cancel,Fin.val_last]
      rw [ite_eq_right (by omega),prev]
      rfl

private theorem success {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ y, m = ok y ∧ P y := by
  cases m with
  | ret y => exact ⟨y,rfl,(spec_ok _).mp h⟩
  | vis e k => simp at h
  | div => simp at h

theorem monomial_dot {m : ℕ} (cs : Slice U64) (x : ℕ → GF64)
    (length : cs.val.length = m) (small : cs.val.length < 32)
    (values : ∀ j (hj : j < cs.val.length), word cs.val[j] = x j)
    (v : Slice F128) (a : Cube m F128)
    (data : v.val = List.ofFn (a ∘ (Drift.Coding.index m).symm)) :
    Domain.evaluate v cs ⦃ z => z =
      ∑ b, (∏ j, if b j then algebraMap GF64 GF128 (x j.val) else 1) * a b ⦄ := by
  obtain ⟨ws,make,wlen,coefficient⟩ := success (weights cs x small values)
  rw [length] at wlen coefficient
  apply spec_mono (eval_weights v cs ws make (by rw [wlen,data,List.length_ofFn]))
  intro out eq
  rw [eq,data,← (Drift.Coding.index m).symm.sum_comp,← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [wlen]
  intro i hi hj
  rw [List.getElem_zipWith,List.getElem_ofFn,List.getElem_ofFn,embed,coefficient]
  have bound : i < 2^m := by simpa using hj
  have product := Monomials.product x ((Drift.Coding.index m).symm ⟨i,bound⟩)
  rw [Equiv.apply_symm_apply] at product
  dsimp only at product
  simp only [product,map_prod,apply_ite (algebraMap GF64 GF128),map_one,Function.comp_apply]

theorem weighted {d : Domain} {pos : Usize} {x : ℕ → GF64}
    (table : Coordinates d pos x) {m : ℕ} (depth : d.tw.val.length = m)
    (v : Slice F128) (a : Cube m F128)
    (data : v.val = List.ofFn (a ∘ (Drift.Coding.index m).symm)) :
    d.terminal_value v pos ⦃ z => z =
      ∑ b, (∏ j, if b j then algebraMap GF64 GF128 (x j.val) else 1) * a b ⦄ := by
  obtain ⟨cs,read,sz,entries⟩ := success
    (coordinates table 0#usize d.tw.len (by simp) (le_refl _))
  have length : cs.deref.val.length = m := by
    simpa [alloc.vec.Vec.deref,Slice.len,depth] using sz
  have values : ∀ j (hj : j < cs.deref.val.length), word cs.deref.val[j] = x j := by
    intro i hi
    simpa [alloc.vec.Vec.deref] using entries i (by simpa [alloc.vec.Vec.deref] using hi)
  have small : cs.deref.val.length < 32 := by rw [length,← depth]; exact table.depth
  rw [Domain.terminal_value,read,bind_ok]
  exact monomial_dot cs.deref x length small values v a data

open Polynomial
theorem evaluation {s : Outer.Schedule} (points : s.Position ↪ GF128)
    (fits : s.shape.m ≤ s.logN) (i : s.Position)
    {d : Domain} {pos : Usize} {x : ℕ → GF64}
    (table : Coordinates d pos x) (depth : d.tw.val.length = s.shape.m)
    (factors : ∀ j : Fin s.shape.m, algebraMap GF64 GF128 (x j.val) =
      eval (points i) (RS.Additive.factor points fits j))
    (v : Slice F128) (a : s.Column GF128)
    (data : v.val = List.ofFn (a ∘ (Drift.Coding.index s.shape.m).symm)) :
    d.terminal_value v pos ⦃ z => z = (RS.Additive.code points fits).encode a i ⦄ := by
  apply spec_mono (weighted table depth v a data)
  intro z hz
  rw [hz]
  change _ = eval (points i) (RS.Additive.expand points fits a)
  simp only [RS.Additive.expand,LinearMap.coe_mk,AddHom.coe_mk,eval_finsetSum,eval_smul,
    smul_eq_mul,RS.Additive.element,eval_prod,apply_ite (eval (points i)),eval_one,factors]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

structure Table (m n : ℕ) (d : Domain) : Prop where
  depth : d.tw.val.length = m
  length : ∀ j (hj : j < d.tw.val.length), d.tw.val[j].val.length = 2^(n-(j+1))
  cell : ∀ j (hj : j < d.tw.val.length) k (hk : k < d.tw.val[j].val.length),
    word d.tw.val[j].val[k] = Subspace.value j (evalWord (k <<< (j+1)))

theorem Table.coordinates {d : Domain} {m n : ℕ} (t : Table m n d)
    (fits : m ≤ n) (small : m < 32) (pos : Usize) (bound : pos.val < 2^n) :
    Coordinates d pos (fun j => Subspace.value j (evalWord pos.val)) := by
  have depth := t.depth
  have space : ∀ j (hj : j < d.tw.val.length),
      pos.val >>> (j+1) < d.tw.val[j].val.length := by
    intro j hj
    rw [Nat.shiftRight_eq_div_pow,t.length j hj,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← pow_add,Nat.sub_add_cancel (by omega)]
    exact bound
  refine ⟨by omega,space,?_⟩
  intro j hj
  rw [t.cell j hj _ (space j hj)]
  exact (Subspace.lookup (by omega : j < 64) pos.val).symm

theorem Table.evaluate {s : Outer.Schedule} {d : Domain} (t : Table s.shape.m s.logN d)
    (size : s.logN ≤ 64) (fits : s.shape.m ≤ s.logN) (small : s.shape.m < 32)
    (i : s.Position) (pos : Usize) (index : pos.val = i.val)
    (v : Slice F128) (a : s.Column GF128)
    (data : v.val = List.ofFn (a ∘ (Drift.Coding.index s.shape.m).symm)) :
    d.terminal_value v pos ⦃ z =>
      z = (RS.Additive.code (RS.domain s size) fits).encode a i ⦄ := by
  have coord := t.coordinates fits small pos (by rw [index]; exact i.isLt)
  rw [index] at coord
  exact evaluation _ fits i coord t.depth (Subspace.factor size fits i) v a data

end Ironwood.Verifier.Rust.Native
