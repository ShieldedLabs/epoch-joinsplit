import Review.FieldTrace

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

variable (c : Online.Context) (key : I → Online.Input c)
  (decode : ∀ i, Online.Reply c (key i) ≃ Fin m × A)

def failures (f : List (I × Fin m × A)) : Online.Log :=
  f.map fun z : I × Fin m × A => ⟨⟨c,key z.1⟩,(decode z.1).symm z.2⟩

theorem factor [Nonempty A] (structured : branch c ≠ none) (ids : List I) (h : Online.Log)
    (pay : Online.Log → Option (I × A) → ℝ) :
    independent (scope c (Search.find key decode ids).run) h pay =
      𝔼 z : A, draw ids
        (fun t => pay (h ++ liftLog c (t.log key decode z)) (some (t.winner,z)))
        (fun f => pay (h ++ failures c key decode f) none) := by
  induction ids generalizing h with
  | nil => simp [Search.find,scope,independent,draw,failures]
  | cons i ids ih =>
    rw [Search.find,scope,independent,ite_eq_right structured]
    let step := fun y : Fin m × A =>
      let l := h ++ [⟨⟨c,key i⟩,(decode i).symm y⟩]
      if y.1 = 0 then pay l (some (i,y.2))
      else independent (scope c (Search.find key decode ids).run) l pay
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
      simp [step,log,liftLog]
    · simp only [step,ite_eq_right tag,ih]
      rw [expect_comm]
      simp only [log,failures,liftLog,List.cons_append,List.map_cons,List.append_assoc,
        List.nil_append]

end Review.Fields.SearchTape
