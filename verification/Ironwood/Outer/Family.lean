module
public import Drift.Oracle.Proofs.Allowance
import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A shared oracle partitions into local logs. A context may choose its
allowance using earlier history, up to (but excluding) its first answer.
The choice is then immutable, including on abandoned branches. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Family
open Drift Finset
open scoped Classical BigOperators

variable {C : Type} {K : C → Type} (O : ∀ c, K c → Type)
abbrev Oracle (i : Sigma K) := O i.1 i.2
abbrev History := Log (Oracle O)

variable {O}

def select (c : C) : Entry (Oracle O) → Option (Entry (O c))
  | ⟨⟨b,i⟩,a⟩ => if e : b = c then some (e ▸ (⟨i,a⟩ : Entry (O b))) else none

def slice (l : History O) (c : C) : Log (O c) := l.filterMap (select c)

variable (l : History O) {b c : C} {i : K b} (a : O b i)

theorem same :
    slice (l ++ [⟨⟨b,i⟩,a⟩] : History O) b = slice l b ++ [⟨i,a⟩] := by
  simp [slice,select]

theorem other (ne : b ≠ c) :
    slice (l ++ [⟨⟨b,i⟩,a⟩] : History O) c = slice l c := by
  simp [slice,select,ne]

variable [∀ c, DecidableEq (K c)]

theorem lookup (c : C) (j : K c) :
    (slice l c).lookup j = l.lookup ⟨c,j⟩ := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨⟨b,i⟩,a⟩ := e
    by_cases eq : b = c
    · subst b
      by_cases same : i = j
      · subst j
        simp [slice,select,Log.lookup]
      · have ne : (⟨c,i⟩ : Sigma K) ≠ ⟨c,j⟩ := by simpa using same
        simpa [slice,select,Log.lookup,ne,same] using ih
    · have ne : (⟨b,i⟩ : Sigma K) ≠ ⟨c,j⟩ := fun h => eq (congrArg Sigma.fst h)
      simpa [slice,select,Log.lookup,ne,eq] using ih

theorem clean (ok : l.Clean) (c : C) : (slice l c).Clean := by
  induction ok with
  | empty => exact .empty
  | @fresh h k a _ miss ih =>
    obtain ⟨b,i⟩ := k
    by_cases eq : b = c
    · subst c
      rw [same]
      exact Log.Clean.fresh (O := O b) (i := i) a ih ((lookup h b i).trans miss)
    · rw [other h a eq]
      exact ih

variable [∀ c i, Fintype (O c i)] [∀ c i, Nonempty (O c i)]
    {cost : ∀ c, Log (O c) → ℝ}

/-- The account chosen for the current key is the one in force before
the answer. Unused contexts may still change at zero balance. -/
structure Book (cost : ∀ c, Log (O c) → ℝ) where
  localAt : History O → ∀ c, Allowance (cost c)
  stable : ∀ l b (i : K b) (a : O b i) c, b = c ∨ slice l c ≠ [] →
    localAt (l ++ [⟨⟨b,i⟩,a⟩]) c = localAt l c

namespace Book
variable (book : Book cost)

def balance (l : History O) (c : C) := (book.localAt l c).value (slice l c)

theorem unchanged (ne : b ≠ c) :
    book.balance (l ++ [⟨⟨b,i⟩,a⟩]) c = book.balance l c := by
  unfold balance
  rw [other l a ne]
  by_cases h : slice l c = []
  · rw [h,Allowance.empty,Allowance.empty]
  · rw [book.stable _ _ _ _ _ (.inr h)]

variable [Fintype C]

def total (cost : ∀ c, Log (O c) → ℝ) (l : History O) :=
  ∑ c, cost c (slice l c)

def combined (book : Book cost) : Allowance (total cost) where
  value l := ∑ c, book.balance l c
  empty := by simp [balance,show ∀ c, slice ([] : History O) c = [] from fun _ => rfl,Allowance.empty]
  nonneg l := sum_nonneg fun c _ => (book.localAt l c).nonneg _
  drift := by
    rintro l ok ⟨b,i⟩ miss
    let rest := ∑ c ∈ univ.erase b, (book.balance l c - cost c (slice l c))
    have split (h : History O) :
        (∑ c, book.balance h c) - total cost h =
          book.balance h b - cost b (slice h b) +
          ∑ c ∈ univ.erase b, (book.balance h c - cost c (slice h c)) := by
      rw [total, ← sum_sub_distrib]
      exact (add_sum_erase _ _ (mem_univ b)).symm
    have freeze (a : O b i) :
        (∑ c ∈ univ.erase b, (book.balance (l ++ [⟨⟨b,i⟩,a⟩]) c -
          cost c (slice (l ++ [⟨⟨b,i⟩,a⟩]) c))) = rest := by
      apply sum_congr rfl
      intro c hc
      have ne := (mem_erase.mp hc).1.symm
      rw [book.unchanged l a ne,other l a ne]
    simp only [split,freeze,Finset.expect_add_distrib,Fintype.expect_const]
    apply add_le_add_left
    have fresh : (slice l b).lookup i = none := (lookup l b i).trans miss
    refine le_trans (Finset.expect_le_expect ?_) ((book.localAt l b).drift _ (clean l ok b) i fresh)
    intro a _
    simp only [balance,same,book.stable _ _ _ _ _ (.inl rfl),le_refl]

end Book
end Ironwood.Outer.Family
