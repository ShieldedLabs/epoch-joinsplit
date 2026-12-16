module
public import library.Theorems

/-! A disjoint union of ideal query families shares one chronological log. -/
@[expose] public section
namespace Ironwood.Outer
variable {Q R : Type} (O : Q → Type) (P : R → Type)

abbrev Join : Q ⊕ R → Type
  | .inl i => O i
  | .inr i => P i

instance [∀ i, Fintype (O i)] [∀ i, Fintype (P i)] (k : Q ⊕ R) :
    Fintype (Join O P k) := by cases k <;> simp only [Join] <;> infer_instance

instance [∀ i, Nonempty (O i)] [∀ i, Nonempty (P i)] (k : Q ⊕ R) :
    Nonempty (Join O P k) := by cases k <;> simp only [Join] <;> infer_instance

end Ironwood.Outer
