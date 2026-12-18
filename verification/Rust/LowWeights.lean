import Rust.FoldedSum

/-! The low part of the transpose uses six coordinates. Each position adds
one weighted vector to the same prefix of the accumulator. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.shear outer.encoder.domain
open Ironwood.Inner Ironwood.Verifier.Arithmetic Drift.Binary Monomials
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

abbrev Low := Aeneas.Std.Array F128 64#usize

def LowAt (v : Low) (q : ℕ) (f : ℕ → F128) :=
  ∀ j, j < q → lookup v.val j = f j

theorem low_add (v : Low) (b : Words) (x : ℕ → GF64)
    (data : Represents b 64 (coeff x 6)) (w : F128) (q : Usize) (small : q.val ≤ 64) :
    add_weights v b.deref w q ⦃ u => LowAt u q.val
      (fun j => lookup v.val j + w * algebraMap GF64 GF128 (coeff x 6 j)) ⦄ := by
  have len : b.deref.val.length = 64 := by simpa [alloc.vec.Vec.deref] using data.1
  unfold add_weights add_weights_loop
  apply loop.spec_decr_nat (fun p => q.val - p.2.val)
    (fun p => p.2.val ≤ q.val ∧ LowAt p.1 q.val (fun j => lookup v.val j +
      if j < p.2.val then w * algebraMap GF64 GF128 (coeff x 6 j) else 0))
  · rintro ⟨u,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [add_weights_loop.body]
    split
    · have lt : i.val < q.val := by scalar_tac
      have size : u.val.length = 64 := u.property
      step as ⟨a,ha⟩
      step as ⟨t,ht⟩
      have basis : word t = coeff x 6 i.val := by
        rw [ht]
        simpa [alloc.vec.Vec.deref] using data.2 i.val (by rw [data.1]; omega)
      apply spec_bind (mul_base w t)
      rintro _ rfl
      rw [xor_eq,bind_ok]
      step as ⟨u',hu⟩
      step as ⟨i',inc⟩
      refine ⟨by omega,?_,by omega⟩
      intro j hj
      have h := inv j hj
      simp only [lookup,List.getElem?_eq_getElem (show j < u.val.length by omega),Option.getD_some] at h
      rw [hu,inc,lookup,Array.set_val_eq,List.getElem?_eq_getElem (by rw [List.length_set]; omega),
        Option.getD_some,List.getElem_set]
      by_cases eq : i.val = j
      · subst j
        simp [ha,embed,basis,show u.val[i.val] = lookup v.val i.val by simpa [lookup] using h]
      · simp only [ite_eq_right eq,h,lookup,show (j < i.val + 1) ↔ (j < i.val) by omega]
    · apply (spec_ok _).mpr
      intro j hj
      simpa only [ite_true,show j < i.val by scalar_tac] using inv j hj
  · simp [LowAt]

def factor (p : Usize) (j : ℕ) : F128 :=
  algebraMap GF64 GF128 (coeff (fun i => Subspace.value i (evalWord p.val)) 6 j)

def lowSum (ps : List Usize) (ws : List F128) (j : ℕ) :=
  (List.zipWith (fun p w => w * factor p j) ps ws).sum

theorem low_sum {m n k : ℕ} {d : Domain} (table : Table m n d)
    (small : n < 32) (fits : m ≤ n) (depth : 6 ≤ m)
    (ids : Slice Usize) (p : Fin k → Fin (2^n))
    (order : ids.val = List.ofFn fun j => Positions.index small (p j))
    (ws : Slice F128) (w : Fin k → F128) (draw : ws.val = List.ofFn w)
    (q : Usize) (cap : q.val ≤ 64) :
    low_weights d ids ws q ⦃ v => LowAt v q.val (lowSum ids.val ws.val) ⦄ := by
  let terms (j : ℕ) := List.zipWith (fun a y => y * factor a j) ids.val ws.val
  have size : ids.val.length = k := by rw [order,List.length_ofFn]
  have same : ws.val.length = k := by rw [draw,List.length_ofFn]
  have len (j) : (terms j).length = k := by simp [terms,size,same]
  simp only [low_weights,F128.ZERO,bind_ok,low_weights_loop]
  apply loop.spec_decr_nat (fun r => k - r.2.val)
    (fun r => r.2.val ≤ k ∧ LowAt r.1 q.val (fun j => ((terms j).take r.2.val).sum))
  · rintro ⟨v,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [low_weights_loop.body]
    split
    · have lt : i.val < k := by scalar_tac
      step as ⟨pos,hp⟩
      have bound : pos.val < 2^n := by
        simp only [hp,order,List.getElem_ofFn]
        exact (p ⟨i.val,lt⟩).isLt
      let x := fun j => Subspace.value j (evalWord pos.val)
      apply spec_bind (coordinates (table.coordinates fits (by omega) pos bound)
        0#usize 6#usize (by decide) (by rw [table.depth]; exact depth))
      rintro cs ⟨sz,entries⟩
      have count : cs.deref.val.length = 6 := by simpa [alloc.vec.Vec.deref] using sz
      have values : ∀ j (hj : j < cs.deref.val.length), word cs.deref.val[j] = x j := by
        intro j hj
        simpa [alloc.vec.Vec.deref,x] using entries j (by simpa [alloc.vec.Vec.deref] using hj)
      apply spec_bind (Monomials.weights cs.deref x (by omega) values)
      intro b hb
      rw [count] at hb
      step as ⟨y,hy⟩
      apply spec_bind (low_add v b x hb y q cap)
      intro u hu
      step as ⟨i',inc⟩
      refine ⟨by omega,?_,by omega⟩
      intro j hj
      dsimp only
      rw [inc,List.take_succ_eq_append_getElem (by rw [len]; omega),List.sum_append,
        List.sum_singleton,hu j hj]
      dsimp only
      rw [inv j hj]
      simp only [terms,List.getElem_zipWith,hy,x,hp,factor]
    · apply (spec_ok _).mpr
      intro j hj
      have stop : i.val = (terms j).length := by rw [len]; scalar_tac
      rw [inv j hj]
      dsimp only
      rw [stop,List.take_length]
      rfl
  · refine ⟨by simp,?_⟩
    intro j hj
    change (List.replicate 64 (0 : F128))[j]?.getD 0 = ((terms j).take 0).sum
    rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),List.getElem_replicate]
    simp

end Ironwood.Verifier.Rust.Native
