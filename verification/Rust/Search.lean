import Rust.Pivot

/-! Search for a nonzero coefficient in the remaining equations.
The search can also exhaust the slice, in which case the entire
remaining column is zero. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Gauss
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.terminal
set_option maxHeartbeats 1000000

variable {n : ℕ} {a : Matrix} {i j : Usize}

theorem search {p : Fin n} (index : p.val = j.val)
    (le : i.val ≤ a.val.length)
    (free : ∀ k (hk : k < a.val.length), i.val ≤ k → Free n j.val a.val[k]) :
    echelon_loop0_loop0 a j i ⦃ r =>
      i.val ≤ r.val ∧ r.val ≤ a.val.length ∧
      (∀ k (hk : k < a.val.length), i.val ≤ k → k < r.val → coeff a.val[k] p = 0) ∧
      ∀ h : r.val < a.val.length, coeff a.val[r.val] p ≠ 0 ⦄ := by
  unfold echelon_loop0_loop0
  apply loop.spec_decr_nat (fun r => a.val.length - r.val)
    (fun r => i.val ≤ r.val ∧ r.val ≤ a.val.length ∧
      ∀ k (hk : k < a.val.length), i.val ≤ k → k < r.val → coeff a.val[k] p = 0)
  · rintro r ⟨lo,hi,zeros⟩
    simp only [echelon_loop0_loop0.body]
    split
    · have h : r.val < a.val.length := by scalar_tac
      step as ⟨v,hv⟩
      have bound : j.val < v.val.length := by
        rw [hv,(free r.val h lo).1,← index]; exact p.isLt
      step as ⟨x,hx⟩
      have value : x = coeff v p := by simp [hx,coeff,index,List.getElem?_eq_getElem bound]
      simp only [F128.ZERO,Native.compare_eq,bind_ok,decide_eq_true_eq,value,hv]
      split
      · rename_i zero
        step as ⟨r',advance⟩
        refine ⟨by omega,by omega,?_,by omega⟩
        intro k hk low high
        by_cases hit : k = r.val
        · subst k; exact zero
        exact zeros k hk low (by omega)
      · rename_i ne
        exact (spec_ok _).mpr ⟨lo,hi,zeros,fun _ => ne⟩
    · exact (spec_ok _).mpr ⟨lo,hi,zeros,fun h => by exfalso; scalar_tac⟩
  · exact ⟨le_rfl,le,fun _ _ h lt => (Nat.not_lt_of_ge h lt).elim⟩

private def Exchange (u v : List Line) (i : ℕ) :=
  ∀ k (h : k < u.length), ∃ l, ∃ g : l < v.length,
    (if k < i then l = k else i ≤ l) ∧ u[k] = v[l]

private theorem transport {u v : List Line} (P : ℕ → Line → Prop)
    (stable : ∀ k l, i.val ≤ k → i.val ≤ l → ∀ w, P l w → P k w)
    (ex : Exchange u v i.val) (holds : ∀ k (h : k < v.length), P k v[k]) :
    ∀ k (h : k < u.length), P k u[k] := by
  intro k h
  obtain ⟨l,g,rel,same⟩ := ex k h
  rw [same]
  split at rel
  · subst l; exact holds _ _
  exact stable _ _ (by omega) rel _ (holds l g)

private theorem exchange {u v : List Line} {b c : ℕ}
    (len : u.length = v.length) (lo : b ≤ c) (hi : c < v.length)
    (first : u[b]! = v[c]!) (last : u[c]! = v[b]!)
    (rest : ∀ k, k ≠ b → k ≠ c → u[k]! = v[k]!) : Exchange u v b := by
  intro k h
  by_cases hb : k = b
  · subst k
    rw [getElem!_pos u _ h,getElem!_pos v _ hi] at first
    exact ⟨c,hi,by simp [lo],first⟩
  by_cases hc : k = c
  · subst k
    rw [getElem!_pos u _ h,getElem!_pos v _ (lo.trans_lt hi)] at last
    exact ⟨b,lo.trans_lt hi,by simp [Nat.not_lt_of_ge lo],last⟩
  have eq := rest k hb hc
  rw [getElem!_pos u _ h,getElem!_pos v _ (by omega)] at eq
  exact ⟨k,by omega,by split <;> omega,eq⟩

theorem swap {r : Usize} (lo : i.val ≤ r.val) (hi : r.val < a.val.length)
    (P : ℕ → Line → Prop)
    (stable : ∀ k l, i.val ≤ k → i.val ≤ l → ∀ w, P l w → P k w)
    (holds : ∀ k (h : k < a.val.length), P k a.val[k]) :
    core.slice.Slice.swap a i r ⦃ b =>
      b.val.length = a.val.length ∧
      (∀ h : i.val < b.val.length, b.val[i.val] = a.val[r.val]) ∧
      (∀ k (h : k < b.val.length), P k b.val[k]) ∧
      ∀ x : Fin n → F128, solves b.val x ↔ solves a.val x ⦄ := by
  apply spec_mono (core.slice.Slice.swap_spec a i r (lo.trans_lt hi) hi)
  rintro b ⟨len,first,last,rest⟩
  change b.val.length = a.val.length at len
  have fwd := exchange len lo hi first last rest
  have rev := exchange len.symm lo (by omega) last.symm first.symm
    (fun k h g => (rest k h g).symm)
  refine ⟨len,fun h => ?_,transport P stable fwd holds,?_⟩
  · rwa [getElem!_pos b.val _ h,getElem!_pos a.val _ hi] at first
  intro x
  constructor
  · intro ok w hw
    obtain ⟨k,h,rfl⟩ := List.getElem_of_mem hw
    obtain ⟨l,g,_,eq⟩ := rev k h
    rw [eq]; exact ok _ (List.getElem_mem _)
  · intro ok w hw
    obtain ⟨k,h,rfl⟩ := List.getElem_of_mem hw
    obtain ⟨l,g,_,eq⟩ := fwd k h
    rw [eq]; exact ok _ (List.getElem_mem _)

end Ironwood.Verifier.Rust.Gauss
