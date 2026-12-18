import Review.Simulation.PrefixField

/-! The public path and work tape are fixed before averaging the
mask, weights and multiplier. Reject a zero multiplier on both sides. -/
noncomputable section
namespace Review.Prefix
open Drift Ironwood Boundary OuterProof Fields Finset Privacy.RS Composition
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw

theorem uniform {A : Type} [Fintype A] [Nonempty A] {f g : A → ℝ} {ε : ℝ}
    (ok : ∀ a, |f a - g a| ≤ ε) : |(𝔼 a, f a) - 𝔼 a, g a| ≤ ε :=
  (OuterProof.average _ _ (fun _ => ε) ok).trans (Fintype.expect_const _).le

variable (x : Security.Public) (id : Digest) (h : Online.Log) (I : Circuit) (L : Layout)
  (w : Word) (s : Path) (t : Batching.Tape) (after : Follow)

def publish (α : F) : Follow :=
  if α ≠ 0 then after else fun _ _ => .done false

def masked (v : Masks) (α : F) :=
  𝔼 m, let word := w + scatter m
       s.resume I v α t (Outer.Equation.dot (scatter v) word)
         (outer x id h I L word (fun l p => yes l (publish after α id (some p))))

private theorem zero {A : Type} (p : Algo Online.Oracle A) (h : Online.Log)
    (pay : Online.Log → A → ℝ) (ok : ∀ h a, pay h a = 0) :
    independent p h pay = 0 := by
  induction p generalizing h with
  | done a => exact ok h a
  | query i next ih =>
    rw [independent]
    split
    · split
      · apply ih
      · simp only [ih,Fintype.expect_const]
    · simp only [ih,Fintype.expect_const]

theorem accepted (v : Masks) (α : F) :
    (if α ≠ 0 then 𝔼 m, let word := w + scatter m
                        s.resume I v α t (Outer.Equation.dot (scatter v) word)
                          (outer x id h I L word (fun l p => yes l (after id (some p))))
     else 0) = masked x id h I L w s t after v α := by
  by_cases nz : α ≠ 0
  · simp only [masked,publish,ite_eq_left nz]
  rw [ite_eq_right nz]
  symm
  unfold masked
  refine Eq.trans (expect_congr rfl ?_) (Fintype.expect_const 0)
  intro m _
  rw [Path.resume,score]
  unfold outerScore
  have aux {A : Type} (q : Algo Online.Oracle A) (h : Online.Log)
      (f : Online.Log → A → ℝ) (ok : ∀ l a, f l a = 0) : q.expect h f = 0 := by
    induction q generalizing h with
    | done => apply ok
    | query k g ih =>
      rw [Algo.expect]
      split
      · apply ih
      · simp only [ih,Fintype.expect_const]
  apply aux
  intro l tree
  unfold firstScore
  refine Eq.trans (expect_congr rfl ?_) (Fintype.expect_const 0)
  intro i _
  apply InnerSender.releaseZero
  intro log out
  unfold seen
  apply zero
  rintro h (_|q)
  · rfl
  · simp [publish,nz,yes,Algo.expect]

def pathSim (parent : Privacy.Trees.Parent) :=
  𝔼 k, 𝔼 y, simulated x id h I L s t (publish after) ((controls parent k).sender y)

open Outer Binary Folding Privacy.RS.Concrete in
local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

theorem maskedMean (parent : Privacy.Trees.Parent) :
    (𝔼 v, 𝔼 α, masked x id h I L w s t after v α) =
      𝔼 k, 𝔼 y, 𝔼 z, 𝔼 m, trees x id h I L (w + scatter m) s t (publish after)
        ((controls parent k).sender y) z := by
  unfold masked
  conv_lhs =>
    arg 2; ext v
    rw [expect_comm]
  rw [expect_comm]
  simp only [fun m => disclose x id h I L (w + scatter m) s t (publish after) parent]
  rw [reorder]

theorem publishCap {q : ℕ} (cap : ∀ p, Reference.maxCalls (after id (some p)) ≤ q) (α p) :
    Reference.maxCalls (publish after α id (some p)) ≤ q := by
  unfold publish
  split
  · apply cap
  · simp [Reference.maxCalls]

theorem pathBound (parent : Privacy.Trees.Parent)
    (valid : ∀ m, (s.claim I L).claim.holds (w + scatter m))
    (cap : ∀ p, Reference.maxCalls (after id (some p)) ≤ 2^63) :
    |(𝔼 v, 𝔼 α, masked x id [] I L w s t after v α) - pathSim x id [] I L s t after parent| ≤
      1 / 2^128 + testLoss := by
  rw [maskedMean _ _ _ _ _ _ _ _ _ parent,pathSim,← independentLoss parent (s.claim I L)]
  unfold Fields.failure
  rw [← Fintype.expect_const (ι := Choices) (1 / (2:ℝ)^128),← expect_add_distrib]
  apply OuterProof.average
  intro k
  rw [← Fintype.expect_const (ι := Winners) (1 / (2:ℝ)^128),← expect_add_distrib]
  apply OuterProof.average
  intro y
  exact pathPrivacy _ _ _ _ _ _ _ _ _ _ Cache.empty valid (publishCap id after cap)

end Review.Prefix
