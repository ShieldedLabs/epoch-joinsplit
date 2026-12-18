import Review.Sender.InnerSlice

/-! At a fixed sumcheck ciphertext compare the two search programs
round by round. The score may depend on every unsuccessful trial. -/
noncomputable section
namespace Review.InnerSender
open Fields Finset
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
attribute [local irreducible] seek rounds publicRounds scRun

variable (I : Circuit) (bits : Bits) (p : Pads)

def Rounds.Correct (p : Pads) {n : ℕ} (x : State n) (r : Rounds n) :=
  ∀ t : InnerTape, (∀ i < n, t.step i = r.coins i) →
    (scRun I bits t n x).1 = r.clear ∧ scEnd I bits t n x r.clear = r.last p

theorem sumSlice (n : ℕ) (slot : Fin n → Fin 31) (x : Pads → State n)
    (mask : Pads → Msg n) (fixed : ∀ w, (x w).y = (x zeroPads).y) (c : Msg n)
    (f : History → Rounds n → ℝ) (g : History → SumTrace n → ℝ)
    (left : ∀ l r, f l r ≠ 0 → combine n r.clear (mask p) = c)
    (right : ∀ l s, g l s ≠ 0 → ∃ t : InnerTape, (∀ i < n, t.step i = s.coins i) ∧
      combine n (scRun I bits t n (x p)).1 (mask p) = c)
    (eq : ∀ l r, combine n r.clear (mask p) = c →
      r.Correct I bits p (x p) → f l r = g l r.trace) :
    released (rounds I bits p n slot x mask fixed) f = released (publicRounds n slot x mask fixed c) g := by
  induction n with
  | zero =>
    erw [rounds,publicRounds,released_pure,released_pure]
    exact eq _ _ rfl (fun _ _ => ⟨rfl,rfl⟩)
  | succ n ih =>
    obtain ⟨b,c⟩ := c
    let a := pair I bits (x p)
    by_cases hit : a + (mask p).1 = b
    · subst b
      erw [rounds,publicRounds,released_bind,released_bind]
      apply releaseEq
      rintro l ⟨j,v⟩
      simp only [released_bind,released_pure]
      apply ih
      · intro k r paid
        exact (Prod.mk.inj (left _ _ paid)).2
      · intro k s paid
        obtain ⟨t,agree,same⟩ := right _ _ paid
        have now : t.step n = extend v := by simpa using agree n (by omega)
        rw [scStep] at same
        refine ⟨t,fun i hi => by simpa only [ite_eq_right (ne_of_lt hi)] using agree i (by omega),?_⟩
        simp only [advance,← now]
        erw [atPad p (pair I bits (x p)) mask]
        exact (Prod.mk.inj same).2
      · intro k r same correct
        refine eq _ _ (Prod.ext rfl same) ?_
        intro t agree
        have now : t.step n = extend v := by simpa using agree n (by omega)
        have tail := correct t (fun i hi => by
          simpa only [ite_eq_right (ne_of_lt hi)] using agree i (by omega))
        simp only [advance,← now] at tail
        erw [atPad p (pair I bits (x p)) mask] at tail
        refine ⟨?_,tail.2⟩
        rw [scStep]
        exact Prod.ext rfl tail.1
    · erw [rounds,publicRounds]
      simp only [released_bind,released_pure]
      trans (0 : ℝ)
      · apply releaseZero
        intro l y
        apply releaseZero
        intro k r
        by_contra paid
        exact hit (Prod.mk.inj (left _ _ paid)).1
      · symm
        apply releaseZero
        intro l y
        apply releaseZero
        intro k s
        by_contra paid
        obtain ⟨t,_,same⟩ := right _ _ paid
        rw [scStep] at same
        exact hit (Prod.mk.inj same).1

end Review.InnerSender
