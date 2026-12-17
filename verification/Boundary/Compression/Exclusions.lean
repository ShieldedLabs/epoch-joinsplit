import Boundary.Compression.FieldGroup
import Ironwood.Inner.Sumcheck

/-! A rejected field still specifies the excluded point exactly. Work
and challenge filtering therefore consume no additional randomness. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Ironwood.Inner
open scoped Classical
set_option maxHeartbeats 700000

variable {m : ℕ} (accept : GF128 → Prop) (bad : Fin m ↪ GF128)
  (outside : ∀ x, ¬accept x ↔ x ∈ Set.range bad)

def merge : ({x // accept x} ⊕ Fin m) → GF128 := Sum.elim Subtype.val bad

include outside in
theorem merge_bijective : Function.Bijective (merge accept bad) := by
  constructor
  · rintro (x | i) (y | j) eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact False.elim ((outside x.val).mpr ⟨j,eq.symm⟩ x.property)
    · exact False.elim ((outside y.val).mpr ⟨i,eq⟩ y.property)
    · exact congrArg Sum.inr (bad.injective eq)
  · intro x
    by_cases ok : accept x
    · exact ⟨.inl ⟨x,ok⟩,rfl⟩
    obtain ⟨i,rfl⟩ := (outside x).mp ok
    exact ⟨.inr i,rfl⟩

def classify : GF128 ≃ ({x // accept x} ⊕ Fin m) :=
  (Equiv.ofBijective _ (merge_bijective accept bad outside)).symm

theorem decoded {bits : ℕ} (tag : Fin (2^bits)) (x : GF128) :
    (Attempts.decode (tag,classify accept bad outside x)).map Subtype.val =
      if tag.val = 0 ∧ accept x then some x else none := by
  have inv : merge accept bad (classify accept bad outside x) = x :=
    (classify accept bad outside).symm_apply_apply x
  cases eq : classify accept bad outside x with
  | inl y =>
    rw [eq] at inv
    change y.val = x at inv
    subst x
    simp [Attempts.decode,y.property]
  | inr i =>
    rw [eq] at inv
    have fail := (outside x).mpr ⟨i,inv⟩
    simp [Attempts.decode,fail]

def offGrid (x : GF128) := ∀ i, x ≠ LaneSkip.lane gf128Grid.nodes i

def skipClass := classify offGrid (LaneSkip.lane gf128Grid.nodes)
  (by intro x; simp [offGrid,Set.mem_range,eq_comm])

def stepClass (y : GF128) :=
  classify (fun x => Sumcheck.eqWeight y x ≠ 0)
    (⟨fun _ : Fin 1 => 1+y,fun _ _ _ => Subsingleton.elim ..⟩ : Fin 1 ↪ GF128)
    (by intro x; rw [SC.filter]; simp [Set.mem_range,eq_comm]; rfl)

theorem skip_decoded (t : Fin (2^8)) (z : GF128) :
    (Attempts.decode (t,skipClass z)).map Subtype.val =
      if t.val = 0 ∧ offGrid z then some z else none :=
  decoded ..

theorem step_decoded (t : Fin (2^6)) (y x : GF128) :
    (Attempts.decode (t,stepClass y x)).map Subtype.val =
      if t.val = 0 ∧ x ≠ 1 + y then some x else none := by
  unfold stepClass
  rw [decoded]; by_cases ok : x ≠ 1 + y <;> simp [SC.filter,ok]

def unexcluded (A : Type) : A ≃ (A ⊕ Fin 0) where
  toFun := Sum.inl
  invFun := Sum.elim id Fin.elim0
  left_inv _ := rfl
  right_inv a := by rcases a with _|z; rfl; exact Fin.elim0 z

end Ironwood.Boundary.Simulator
