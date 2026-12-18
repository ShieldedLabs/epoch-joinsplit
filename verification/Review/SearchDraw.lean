import Review.Logged

/-! Separate a winning payload from the work used to obtain it. This is
an equality of expectations for arbitrary observations of the entire log,
including the case where the search exhausts every candidate. -/
noncomputable section
namespace Review.Fields.SearchTape
open DriftLab Ironwood Boundary OuterProof Finset
open scoped Classical BigOperators
variable {I A : Type} {m : ℕ} [NeZero m] [Fintype A]

/-- Draw the tag first. A miss needs its own logged payload. The winner
uses a separate uniform draw, independent of this recursion. -/
def draw : List I → (SearchTape I m A → ℝ) → (List (I × Fin m × A) → ℝ) → ℝ
  | [], _, abort => abort []
  | i :: ids, pay, abort => 𝔼 b : Fin m,
    if b = 0 then pay ⟨[],i⟩
    else 𝔼 y : A, draw ids (fun t => pay ⟨(i,b,y) :: t.failed,t.winner⟩)
      (fun f => abort ((i,b,y) :: f))

theorem congr (ids : List I) (f g : SearchTape I m A → ℝ)
    (abort : List (I × Fin m × A) → ℝ) (same : ∀ t, t.Valid ids → f t = g t) :
    draw ids f abort = draw ids g abort := by
  induction ids generalizing f g abort with
  | nil => rfl
  | cons i ids ih =>
    rw [draw,draw]
    apply expect_congr rfl
    intro b _
    split
    · exact same _ ⟨⟨ids,rfl⟩,by simp⟩
    · rename_i miss
      apply expect_congr rfl
      intro y _
      apply ih
      intro t valid
      apply same
      obtain ⟨⟨rest,rfl⟩,failed⟩ := valid
      exact ⟨⟨rest,rfl⟩,by simpa only [List.forall_mem_cons] using And.intro miss failed⟩

theorem average {Z : Type} [Fintype Z] [Nonempty Z] (ids : List I)
    (pay : SearchTape I m A → Z → ℝ) :
    draw ids (fun t => 𝔼 z, pay t z) (fun _ => 0) =
      𝔼 z, draw ids (fun t => pay t z) (fun _ => 0) := by
  induction ids generalizing pay with
  | nil => simp [draw]
  | cons i ids ih =>
    simp only [draw]
    conv_rhs => rw [expect_comm]
    apply expect_congr rfl
    intro b _
    by_cases hb : b = 0
    · simp only [ite_eq_left hb]
    · simp only [ite_eq_right hb]
      conv_rhs => rw [expect_comm]
      apply expect_congr rfl
      intro y _
      exact ih (fun t z => pay ⟨(i,b,y) :: t.failed,t.winner⟩ z)

variable {Q : Type} {O : Q → Type} [∀ q, Fintype (O q)] (key : I → Q)
  (decode : ∀ i, O (key i) ≃ Fin m × A)

def failures (f : List (I × Fin m × A)) : Log O :=
  f.map fun z : I × Fin m × A => ⟨key z.1,(decode z.1).symm z.2⟩

theorem factor [Nonempty A] (ids : List I) (pay : Log O → Option (I × A) → ℝ) :
    logged (Search.find key decode ids).run pay =
      𝔼 z : A, draw ids
        (fun t => pay (t.log key decode z) (some (t.winner,z)))
        (fun f => pay (failures key decode f) none) := by
  induction ids generalizing pay with
  | nil => simp [Search.find,logged,draw,failures]
  | cons i ids ih =>
    rw [Search.find,logged]
    let step := fun y : Fin m × A =>
      let e : Entry O := ⟨key i,(decode i).symm y⟩
      if y.1 = 0 then pay [e] (some (i,y.2))
      else logged (Search.find key decode ids).run (fun l => pay (e :: l))
    refine (Fintype.expect_equiv (decode i) _ step ?_).trans ?_
    · intro y
      dsimp only [step]
      rw [Equiv.symm_apply_apply]
      split <;> rfl
    rw [← univ_product_univ,expect_product]
    simp only [draw]
    conv_rhs => rw [expect_comm]
    apply expect_congr rfl
    intro b _
    by_cases tag : b = 0
    · subst b
      simp [step,log]
    · simp only [step,ite_eq_right tag,ih]
      rw [expect_comm]
      rfl

theorem success [Nonempty A] (ids : List I) (pay : Log O → I × A → ℝ) :
    released (Search.find key decode ids) pay =
      𝔼 z : A, draw ids (fun t => pay (t.log key decode z) (t.winner,z)) (fun _ => 0) :=
  factor key decode ids (fun l y => y.elim 0 (pay l))

end Review.Fields.SearchTape
