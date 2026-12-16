module
public import Ironwood.Outer.Profile
public import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field

/-! Stop on the first k distinct draws, or on tape exhaustion. Sorting
for transmission forgets the order of discovery. The law below compares
exactly this observable set with the image of the ideal random injection. -/
@[expose] public section
namespace Ironwood.Verifier.Positions
open Finset
open scoped BigOperators

variable {I : Type} [DecidableEq I] {k m : ℕ}

def collect (k : ℕ) (seen : Finset I) : List I → Finset I
  | [] => seen
  | x :: xs => if seen.card < k then collect k (insert x seen) xs else seen

def select (k : ℕ) (t : Fin m → I) := collect k ∅ (List.ofFn t)

/-- Number of draws actually consumed, including duplicates. -/
def consumed (k : ℕ) (seen : Finset I) : List I → ℕ
  | [] => 0
  | x :: xs => if seen.card < k then 1 + consumed k (insert x seen) xs else 0

theorem full (s : Finset I) (xs : List I) (h : (collect k s xs).card < k) :
    collect k s xs = s ∪ xs.toFinset := by
  induction xs generalizing s with
  | nil => simp [collect]
  | cons x xs ih =>
    rw [collect] at h ⊢
    split
    · rename_i small
      rw [ite_eq_left small] at h
      rw [ih _ h]
      simp
    · split at h <;> contradiction

theorem size (s : Finset I) (xs : List I) (h : s.card ≤ k) : (collect k s xs).card ≤ k := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    rw [collect]
    split
    · exact ih _ ((card_insert_le x s).trans (by omega))
    · exact h

theorem rename {J : Type} [DecidableEq J] (e : I ↪ J) (s : Finset I) (xs : List I) :
    collect k (s.map e) (xs.map e) = (collect k s xs).map e := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,collect,card_map]
    split
    · rw [← map_insert,ih]
    · rfl

noncomputable section
variable [Fintype I]

private theorem symmetrize {A : Type} [Fintype A] (g : A → Finset I)
    (act : Equiv.Perm I → Equiv.Perm A)
    (law : ∀ σ a, g (act σ a) = (g a).map σ.toEmbedding) (f : Finset I → ℝ) :
    (𝔼 a, f (g a)) = 𝔼 a, 𝔼 σ : Equiv.Perm I, f ((g a).map σ.toEmbedding) := by
  rw [expect_comm]
  symm
  refine (expect_congr rfl (g := fun _ => 𝔼 a, f (g a)) ?_).trans (Fintype.expect_const _)
  intro σ _
  exact Fintype.expect_equiv (act σ) _ _ fun a => by rw [law]

private theorem orbit [Nonempty (Fin k ↪ I)] (s : Finset I) (h : s.card = k)
    (f : Finset I → ℝ) :
    (𝔼 σ : Equiv.Perm I, f (s.map σ.toEmbedding)) =
    𝔼 e : Fin k ↪ I, f (univ.map e) := by
  rw [symmetrize (fun e : Fin k ↪ I => univ.map e)
    (fun σ => Equiv.embeddingCongr (Equiv.refl _) σ) (by intros; rw [map_map]; rfl)]
  symm
  refine (expect_congr rfl (g := fun _ => 𝔼 σ : Equiv.Perm I, f (s.map σ.toEmbedding)) ?_).trans
    (Fintype.expect_const _)
  intro e _
  obtain ⟨τ,rfl⟩ := Equiv.Perm.exists_map_finset_eq (univ.map e) s (by simp [h])
  symm
  apply Fintype.expect_equiv (Equiv.mulRight τ)
  intro σ
  rw [map_map]
  rfl

theorem law [Nonempty I] [Nonempty (Fin k ↪ I)] (f : Finset I → ℝ) :
    (𝔼 t : Fin m → I, if (select k t).card = k then f (select k t) else 0) =
    (𝔼 t : Fin m → I, if (select k t).card = k then (1 : ℝ) else 0) *
      𝔼 e : Fin k ↪ I, f (univ.map e) := by
  rw [symmetrize (select (I := I) (m := m) k) (fun σ => Equiv.arrowCongr (Equiv.refl _) σ)
    (f := fun s => if s.card = k then f s else 0) (by
      intro σ t
      change collect k ∅ (List.ofFn (fun i => σ (t i))) = _
      rw [List.ofFn_comp']
      simpa [select] using rename (k := k) σ.toEmbedding ∅ (List.ofFn t)), expect_mul]
  apply expect_congr rfl
  intro t _
  by_cases ok : (select k t).card = k
  · simp only [card_map,ok,ite_true,one_mul]
    exact orbit _ ok f
  · simp [ok]

-- Failure means the whole tape fits in a dictionary of k positions. Encode
-- it by that dictionary and m indices. Overcounting here is harmless.
theorem count [Nonempty I] :
    #{t : Fin m → I | (select k t).card < k} ≤ (Fintype.card I)^k * k^m := by
  let expand (z : (Fin k → I) × (Fin m → Fin k)) := z.1 ∘ z.2
  have cover : ∀ t : Fin m → I, (select k t).card < k → ∃ z, expand z = t := by
    intro t small
    let s := select k t
    have seen : ∀ i, t i ∈ s := by
      intro i
      have eq : s = (List.ofFn t).toFinset := by
        simpa [s,select] using full (k := k) ∅ (List.ofFn t) small
      rw [eq]
      exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    let idx : s ↪ Fin k := (Fintype.equivFin s).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact small.le))
    let dict := Function.extend idx (fun i : s => i.val) (fun _ => Classical.arbitrary I)
    refine ⟨(dict,fun i => idx ⟨t i,seen i⟩),?_⟩
    funext i
    exact idx.injective.extend_apply (fun j : s => j.val) (fun _ => Classical.arbitrary I) ⟨t i,seen i⟩
  have sub : (univ.filter (fun t : Fin m → I => (select k t).card < k)) ⊆ univ.image expand := by
    intro t ht
    obtain ⟨z,rfl⟩ := cover t (mem_filter.mp ht).2
    exact mem_image_of_mem _ (mem_univ _)
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

def exhaustion (I : Type) [Fintype I] [DecidableEq I] (k m : ℕ) : ℝ :=
  𝔼 t : Fin m → I, if (select k t).card < k then 1 else 0

def outcome (k : ℕ) (t : Fin m → I) : Option (Finset I) :=
  if (select k t).card = k then some (select k t) else none

theorem distribution [Nonempty I] [Nonempty (Fin k ↪ I)] (pay : Option (Finset I) → ℝ) :
    (𝔼 t : Fin m → I, pay (outcome k t)) =
      exhaustion I k m * pay none + (1 - exhaustion I k m) *
        𝔼 e : Fin k ↪ I, pay (some (univ.map e)) := by
  have cover (t : Fin m → I) : (select k t).card ≤ k :=
    size _ _ (by simp)
  have complement : 1 - exhaustion I k m =
      𝔼 t : Fin m → I, if (select k t).card = k then (1:ℝ) else 0 := by
    rw [exhaustion,← Fintype.expect_const (ι := Fin m → I) (1:ℝ),← expect_sub_distrib]
    apply expect_congr rfl
    intro t _
    rcases (cover t).eq_or_lt with h|h
    · simp [h]
    · simp [h,h.ne]
  rw [complement,← law (fun s => pay (some s)),exhaustion,expect_mul,← expect_add_distrib]
  apply expect_congr rfl
  intro t _
  rcases (cover t).eq_or_lt with h|h
  · simp [outcome,h]
  · simp [outcome,h,h.ne]

theorem rare [Nonempty I] {b : ℕ}
    (certificate : (Fintype.card I)^k * k^m * 2^b ≤ (Fintype.card I)^m) :
    exhaustion I k m ≤ 1 / 2^b := by
  have pos := Fintype.card_pos (α := I)
  rw [exhaustion,expect_eq_sum_div_card,sum_boole,card_univ,Fintype.card_fun,Fintype.card_fin,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (2^b) (count (m := m) (k := k) (I := I))).trans certificate

end
end Ironwood.Verifier.Positions
