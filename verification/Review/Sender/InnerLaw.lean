import Review.Sender.CipherSlice

/-! Sum the exact ciphertext identities. For each successful public
trace there is exactly one private pad yielding its ciphertext. This
holds before normalizing by the probability that the searches succeed. -/
noncomputable section
namespace Review.InnerSender
open Fields Finset
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
open scoped Privacy.Bridge
attribute [local irreducible] send simulate Finset.expect released

variable {Q A B : Type} {O : Q → Type} [∀ q, Fintype (O q)] [Fintype B]

private theorem loggedSum (s : Algo O A) (f : B → Log O → A → ℝ) :
    (∑ b, logged s (f b)) = logged s (fun l a => ∑ b, f b l a) := by
  induction s generalizing f with
  | done => rfl
  | query q next ih =>
    simp only [logged,expect_eq_sum_div_card,← sum_div]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro v _
    exact ih v (fun b l => f b (⟨q,v⟩ :: l))

theorem releaseSum (s : Check O A) (f : B → Log O → A → ℝ) :
    (∑ b, released s (f b)) = released s (fun l a => ∑ b, f b l a) := by
  unfold released
  rw [loggedSum]
  congr 1
  funext l a
  cases a <;> simp

theorem releaseMean (s : Check O A) (f : B → Log O → A → ℝ) :
    (𝔼 b, released s (f b)) = released s (fun l a => 𝔼 b, f b l a) := by
  unfold released
  have aux {X : Type} (x : Algo O X) (g : B → Log O → X → ℝ) :
      (𝔼 b, logged x (g b)) = logged x (fun l a => 𝔼 b, g b l a) := by
    induction x generalizing g with
    | done => rfl
    | query q next ih =>
      simp only [logged]
      rw [expect_comm]
      exact expect_congr rfl fun v _ => ih v (fun b l => g b (⟨q,v⟩ :: l))
  rw [aux]
  congr 1
  funext l a
  cases a <;> simp

variable (I : Circuit) (bits : Bits)

/-- Replacing a uniform private pad by a uniform public ciphertext
preserves every score on released transcripts and their complete logs.
The inverse pad is needed only when the continuation uses private data. -/
theorem exchangePad (pay : Pads → History → InnerProof × Plan → ℝ) :
    (𝔼 p, released (send I bits p) (pay p)) =
      𝔼 c, released (simulate I c) fun l v =>
        pay ((v.2.clear I bits).unmask c) l (v.1,v.2.plan I c) := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
  apply congrArg (fun z : ℝ => z / (univ : Finset Pads).card)
  let portion := fun p c => released (send I bits p)
    (fun l v => if v.1.cipher = c then pay p l v else 0)
  calc
    _ = ∑ p, ∑ c, portion p c := by
      apply sum_congr rfl
      intro p _
      unfold portion
      rw [releaseSum]
      apply releaseEq
      intros
      simp
    _ = ∑ c, ∑ p, portion p c := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro c _
      simp only [portion,slice]
      rw [releaseSum]
      apply releaseEq
      intro l v
      have inv (a p : Pads) : a.unmask p = c ↔ p = a.unmask c := by
        constructor
        · rintro rfl
          exact (Privacy.Bridge.cancel a p).symm
        · rintro rfl
          exact Privacy.Bridge.cancel a c
      simp only [inv]
      rw [sum_ite_eq' _ _ _,ite_eq_left (mem_univ _)]

theorem privacy (pay : History → InnerProof × Plan → ℝ) :
    (𝔼 p, released (send I bits p) pay) =
      𝔼 c, released (simulate I c) fun l v => pay l (v.1,v.2.plan I c) :=
  exchangePad I bits (fun _ => pay)

end Review.InnerSender
