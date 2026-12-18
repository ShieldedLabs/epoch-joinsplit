import Drift.Probability.Proofs.Rank
import Review.Outer.Folds

/-! The 27 surviving anchors and five fresh probes are independent
uniform evaluations on a 7-variable column. Only 32 entries are hidden. -/
noncomputable section
namespace Review.Sender
open Drift Ironwood Outer Inner Binary Folding Terminal Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

private abbrev Z := Point GF128 7 0
private abbrev I := Fin 27 ⊕ Fin 5

private def pad : Head GF128 →ₗ[GF128] Column GF128 where
  toFun u := Terminal.join u 0
  map_add' u v := by
    funext j i
    change Fin.append (u+v) (0 : Tail GF128) _ = Fin.append u (0 : Tail GF128) _ +
      Fin.append v (0 : Tail GF128) _
    generalize Drift.Coding.index 7 i = k
    induction k using Fin.addCases (m := 32) (n := 96) <;> simp
  map_smul' a u := by
    funext j i
    change Fin.append (a • u) (0 : Tail GF128) _ = a * Fin.append u (0 : Tail GF128) _
    generalize Drift.Coding.index 7 i = k
    induction k using Fin.addCases (m := 32) (n := 96) <;> simp

private def read (z : Z) : Head GF128 →ₗ[GF128] GF128 :=
  (Equation.dot (weight z)).comp pad

private theorem collision (u : Head GF128) (nz : u ≠ 0) :
    Drift.Coding.chance (fun z => read z u = 0) ≤ 7 / 2^128 := by
  have h : pad u ≠ 0 := by
    intro eq
    rw [← map_zero pad] at eq
    change Terminal.join u 0 = Terminal.join (0 : Head GF128) 0 at eq
    apply nz
    simpa only [split_join] using congrArg (fun t => (Terminal.split t).1) eq
  have bound := Drift.Coding.eval_zero (pad u) h
  rw [card_gf128] at bound
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,zero_add] at bound
  change Drift.Coding.chance (fun z : Z => eval z (pad u) = 0) ≤ 7 / 2^128
  exact bound

private def system (p : Fin 27 → Z) (z : Fin 5 → Z) :=
  Function.Bijective fun (u : Head GF128) (i : I) => read (Sum.elim p z i) u

private theorem splitSample {A B C : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [Fintype C]
    (f : (A ⊕ B → C) → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (Sum.elim x y) := by
  have h := Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow A B C).symm
    (fun q => f (Sum.elim q.1 q.2)) f (fun _ => rfl)
  rw [← univ_product_univ,expect_product] at h
  exact h.symm

private theorem indicator {A : Type} [Fintype A] (p : A → Prop) :
    Drift.Coding.chance (fun a => ¬p a) = 𝔼 a, if ¬p a then (1 : ℝ) else 0 := by
  apply expect_congr rfl
  intro a _
  by_cases h : p a <;> simp [h]

private theorem square :
    (𝔼 p, 𝔼 z, if ¬system p z then (1 : ℝ) else 0) ≤ 224 / 2^128 := by
  let e : I ≃ Fin 32 := finSumFinEquiv
  let base : I → Head GF128 →ₗ[GF128] GF128 := fun i => LinearMap.proj (e i)
  have start : Function.Bijective (fun v i => base i v) :=
    (e.symm.arrowCongr (Equiv.refl GF128)).bijective
  have h := Drift.Rank.singular base read start (by positivity : (0:ℝ) ≤ 7 / 2^128) collision
  rw [indicator] at h
  rw [splitSample (A := Fin 27) (B := Fin 5) (C := Z)] at h
  unfold system
  refine le_trans h ?_
  norm_num [I]

def regularAt (p : Pins GF128 Third.shape) (z : Points GF128 Third.shape 0) :=
  system (fun i => (Fin.elim0,(p i).2)) z

private def separate : Pins GF128 Third.shape ≃ (Fin 27 → Z) × (Fin 27 → Fin 5 → GF128) where
  toFun p := (fun i => (Fin.elim0,(p i).2),fun i => (p i).1)
  invFun q i := (q.2 i,(q.1 i).2)
  left_inv _ := rfl
  right_inv q := by
    refine Prod.ext (funext fun i => Prod.ext ?_ rfl) rfl
    exact Subsingleton.elim _ _

theorem irregular :
    (𝔼 p, 𝔼 z, if ¬regularAt p z then (1 : ℝ) else 0) ≤ 224 / 2^128 := by
  rw [Fintype.expect_equiv separate (fun p => 𝔼 z, if ¬regularAt p z then (1 : ℝ) else 0) (fun q =>
    𝔼 z, if ¬system q.1 z then (1 : ℝ) else 0) (fun _ => rfl),
    ← univ_product_univ,expect_product]
  dsimp only
  refine le_trans (b := 𝔼 i : Fin 27 → Z, 𝔼 z, if ¬system i z then (1:ℝ) else 0) ?_ square
  apply expect_le_expect
  intro i _
  exact expect_le univ_nonempty fun _ _ => le_rfl

private theorem suffix {n : ℕ} (path : Path GF128 5 n) (p : Point GF128 7 5) :
    (path.project p).2 = p.2 := by
  induction path with
  | start => rfl
  | push _ _ ih => exact ih

theorem regularAdvance (x : State GF128 Third.shape 1) (a : Packet GF128 Third.shape)
    (p : Points GF128 Third.shape 0) (e : Folding.Reply GF128 Third.shape 0)
    (c : Coins GF128 Third.shape 0) (good : regularAt (fun i => (x.pins i).point) p) :
    regular (advance x a p e c) := by
  refine ⟨rfl,?_⟩
  have eq : applyHead (advance x a p e c) = fun u (i : I) =>
      read (Sum.elim (fun j => (Fin.elim0,(x.pins j).point.2)) p i) u := by
    funext u i
    cases i with
    | inr j => rfl
    | inl j =>
      have h : (x.path.push c.2.1).project (x.pins j).point =
          (Fin.elim0,(x.pins j).point.2) :=
        Prod.ext (Subsingleton.elim _ _) (suffix _ _)
      exact congrArg (fun z => read z u) h
  rw [eq]
  exact good

end Review.Sender
