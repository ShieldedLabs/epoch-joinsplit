import Privacy.RSView

/-! One uniform displacement suffices for a statistical test on a frozen
public tape. The solver is untrusted and can even depend on the draw. -/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete
open Drift.Core Ironwood.Inner Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private theorem sparse {X Y : Type} [AddCommGroup X] [Module F X] [Fintype X]
    [Nonempty X] [AddCommGroup Y] [Module F Y] (A : X →ₗ[F] Y)
    (B : Masks .standard →ₗ[F] Y) (accept : X → Prop) (solve : X → Masks .standard)
    (sound : ∀ x, accept x → B (solve x) = A x)
    (miss : ¬ LinearMap.range A ≤ LinearMap.range B) :
    (Draw.uniform X).prob accept ≤ 1 / (2:ℝ)^128 := by
  have existsMiss : ∃ z, ∀ r, B r ≠ A z := by
    by_contra! h
    apply miss
    rintro _ ⟨z,rfl⟩
    exact h z
  obtain ⟨z,hz⟩ := existsMiss
  have bound : Fintype.card (Subtype accept) * Fintype.card F ≤ Fintype.card X := by
    rw [← Fintype.card_prod]
    let pack := fun a : Subtype accept × F => a.1.val + a.2 • z
    apply Fintype.card_le_of_injective pack
    rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ eq
    change x + a • z = y + b • z at eq
    have same : a = b := by
      by_contra ne
      apply hz ((a-b)⁻¹ • (solve y - solve x))
      have h : y - x = (a-b) • z := by
        rw [sub_smul,sub_eq_sub_iff_add_eq_add,← eq,add_comm]
      rw [map_smul,map_sub,sound y hy,sound x hx,← map_sub,h,map_smul,
        inv_smul_smul₀ (sub_ne_zero.mpr ne)]
    subst b
    exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl
  rw [Draw.prob,Draw.mean_uniform,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [Fintype.card_subtype,card_gf128] at bound
  have h := (Nat.cast_le (α := ℝ)).mpr bound
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  simpa using h

abbrev Solver := Word → Masks .standard × Masks .standard
namespace Plan
variable (p : Plan .standard) (c : Claim) (solve : Solver)

def trial (d : LinearMap.ker c.form) : Prop :=
  let (r,u) := solve d.val
  let v := scatter .standard u
  p.view (scatter .standard r) = p.view d.val ∧ p.view v = 0 ∧
    p.tape.first.Moves v ∧ p.tape.middle.Moves v ∧ p.tape.last.Moves v

theorem false_accept (bad : ¬p.pass c) :
    (Draw.uniform (LinearMap.ker c.form)).prob (p.trial c solve) ≤ 1 / (2:ℝ)^128 := by
  by_cases move : p.tape.Protected
  · exact sparse _ (p.view.comp (scatter .standard)) _ (fun d => (solve d.val).1)
      (fun _ h => h.1) (fun cover => bad ⟨cover,move⟩)
  · have no (d) : ¬ p.trial c solve d := fun h => move ⟨(solve d.val).2,h.2⟩
    simp only [Draw.prob,no,ite_false,Draw.mean_const]
    positivity

variable (l : Log (Trees.Oracle F)) (D : View → Trees.Observer F) (abort : ℝ)

def release (test : Option Solver) (value : ℝ) : ℝ :=
  match test with
  | none => if p.pass c then value else abort
  | some solver => (Draw.uniform (LinearMap.ker c.form)).mean fun d =>
      if p.trial c solver d then value else abort

theorem private_release (test : Option Solver) (x : Word) (hx : c.form x = c.target)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y, Trees.Limited b (D y)) :
    |p.release c abort test (p.tape.real l D x) -
     p.release c abort test (p.tape.simulateFrom l D c.dummy)| ≤
      (1 + a + b) / (2:ℝ)^128 := by
  have reject : |abort - abort| ≤ (1 + (a : ℝ) + b) / 2^128 := by
    rw [sub_self,abs_zero]; positivity
  by_cases good : p.pass c
  · have safe := (p.privacy c good l D x hx prior cap).trans
      (show ((a:ℝ) + b) / 2^128 ≤ (1 + a + b) / 2^128 by linarith)
    cases test with
    | none => simpa only [release,good,ite_true] using safe
    | some solver =>
      apply Tape.average
      intro d
      split
      · exact safe
      · exact reject
  cases test with
  | none => simpa only [release,good,ite_false] using reject
  | some solver =>
    simp only [release]
    have unit : |p.tape.real l D x - p.tape.simulateFrom l D c.dummy| ≤ 1 := by
      rw [Tape.real,Tape.simulateFrom,← Draw.mean_sub]
      refine le_trans (Draw.abs_mean_le _ _) ?_
      refine le_trans ?_ (Draw.mean_const (Draw.uniform (Masks .standard)) _).le
      refine Draw.mean_mono _ fun _ _ => abs_sub_le_iff.mpr ?_
      constructor <;> exact (sub_le_self _ (evalProb_nonneg ..)).trans (evalProb_le_one ..)
    rw [← Draw.mean_sub]
    refine le_trans (Draw.abs_mean_le _ _) (le_trans ?_
      ((p.false_accept c solver good).trans (div_le_div_of_nonneg_right ?_ (by positivity))))
    · apply Draw.mean_mono
      intro d _
      split
      · exact unit
      · rw [sub_self,abs_zero]
    · exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg a)) (le_add_of_nonneg_right (Nat.cast_nonneg b))

end Plan
end Ironwood.Privacy.RS.Concrete
