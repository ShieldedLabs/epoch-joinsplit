import Review.Sender.InnerSlice

/-! At a fixed Frobenius ciphertext compare the two search programs
round by round. The score may depend on every unsuccessful trial. -/
noncomputable section
namespace Review.InnerSender
open Fields Finset
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
attribute [local irreducible] seek switches publicSwitches swRun

variable (I : Circuit) (bits : Bits) (p : Pads) (packed : Packed)

def Switches.Correct {n : ℕ} (x : FState n) (r : Switches n) :=
  ∀ t : InnerTape, (∀ i < n, t.frob i = r.coins i) →
    (swRun I bits t packed n x).1 = r.clear

theorem switchSlice (n : ℕ) (slot : Fin n → Fin 31) (x : Pads → FState n)
    (mask : Pads → Messages GF128 n) (c : Messages GF128 n)
    (f : History → Switches n → ℝ) (g : History → SwitchTrace n → ℝ)
    (left : ∀ l r, f l r ≠ 0 → combine n r.clear (mask p) = c)
    (right : ∀ l s, g l s ≠ 0 → ∃ t : InnerTape, (∀ i < n, t.frob i = s.coins i) ∧
      combine n (swRun I bits t packed n (x p)).1 (mask p) = c)
    (eq : ∀ l r, combine n r.clear (mask p) = c →
      r.Correct I bits packed (x p) → f l r = g l r.trace) :
    released (switches p packed n slot x mask) f = released (publicSwitches n slot x mask c) g := by
  induction n with
  | zero =>
    erw [switches,publicSwitches,released_pure,released_pure]
    exact eq _ _ rfl (fun _ _ => rfl)
  | succ n ih =>
    obtain ⟨b,c⟩ := c
    let a := Frobenius.upper (x p) packed
    by_cases hit : a + (mask p).1 = b
    · subst b
      erw [switches,publicSwitches,released_bind,released_bind]
      apply releaseEq
      rintro l ⟨j,v⟩
      simp only [released_bind,released_pure]
      apply ih
      · intro k r paid
        exact (Prod.mk.inj (left _ _ paid)).2
      · intro k s paid
        obtain ⟨t,agree,same⟩ := right _ _ paid
        have now : t.frob n = v := by simpa using agree n (by omega)
        rw [swStep] at same
        refine ⟨t,fun i hi => by simpa only [ite_eq_right (ne_of_lt hi)] using agree i (by omega),?_⟩
        simp only [update,atPad,← now]
        exact (Prod.mk.inj same).2
      · intro k r same correct
        refine eq _ _ (Prod.ext rfl same) ?_
        intro t agree
        have now : t.frob n = v := by simpa using agree n (by omega)
        have tail := correct t (fun i hi => by
          simpa only [ite_eq_right (ne_of_lt hi)] using agree i (by omega))
        simp only [update,atPad,← now] at tail
        rw [swStep]
        exact Prod.ext rfl tail
    · erw [switches,publicSwitches]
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
        rw [swStep] at same
        exact hit (Prod.mk.inj same).1

end Review.InnerSender
