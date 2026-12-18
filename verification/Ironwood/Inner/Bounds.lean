module
public import Ironwood.Inner.Tagged
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Drift Binary BinaryR1CS
open scoped Classical

variable {H D : Type} {N s t : ℕ} (pow : Work) (later : D → Type)
  [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)]

def cost : Query H GF128 D N s t → ℝ
  | .prior (.later (.inr (.inl _))) => ((t : ℝ)+s) / (2^128 * 2^pow.init)
  | .prior (.skip _) => 126 / (2^128 * 2^pow.skip)
  | .step j _ => if j < 7+s+t then 2 / (2^128 * 2^pow.sumcheck) else 0
  | .prior (.mix ..) => 1 / (2^128 * 2^pow.mix)
  | .prior (.later (.inl a)) => if a.level < 7 then 1 / (2^128 * 2^pow.frob) else 0
  | _ => 0

private theorem cancel_filter (n d b : ℕ) (pos : 0 < n) (h : n+d = 2^128) (a : ℝ) :
    a / n * Attempts.fraction n b d = a / (2^128 * 2^b) := by
  rw [Attempts.fraction,← Nat.cast_add,h,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
    div_mul_cancel₀ _ (by positivity),mul_comm ((2:ℝ)^b)]

private theorem unfiltered (n b : ℕ) (pos : 0 < n) :
    Attempts.fraction n b 0 = 1 / 2^b := by
  simp only [Attempts.fraction,Nat.cast_zero,add_zero]
  rw [mul_comm,← div_div,div_self (by positivity)]

set_option maxHeartbeats 1200000 in
theorem price_eq (k : Query H GF128 D N s t × Attempts.Label) :
    price pow later k = cost pow k.1 := by
  obtain ⟨q,l⟩ := k
  let r := reply H GF128 N s t later
  let o := BinaryR1CS.ToPacked.oracle (H := H) (N := N) (b := 7+s+t)
    gf128Grid.nodes (extra (H := H) GF128 s t later)
  have fee (j : Query H GF128 D N s t) (h : ¬ ∃ a, o.key a = j) :
      Frobenius.rate o 7 j = 0 := by simp [Frobenius.rate,Function.extend,h]
  change (highRate q + skipRate gf128Grid.nodes q +
      (Sumcheck.rate (Replies gf128Grid.nodes r) (7+s+t) q + mixRate q) +
      Frobenius.rate o 7 q) * Attempts.fraction
      (Fintype.card (Answer gf128Grid.nodes later q)) ((schedule pow).bits q)
      ((schedule pow).excluded q) = cost pow q
  have free (j : Query H GF128 D N s t) :
      Attempts.fraction (Fintype.card (Answer gf128Grid.nodes later j))
        ((schedule pow).bits j) 0 = 1 / 2^((schedule pow).bits j) :=
    unfiltered _ _ Fintype.card_pos
  rcases q with (e|⟨j,k⟩)
  · cases e with
    | later a =>
      rcases a with a|h|u
      · have e : Frobenius.rate o 7 (o.key a) =
            if a.level < 7 then 1 / (Fintype.card GF128 : ℝ) else 0 := by
          simp only [Frobenius.rate,o.key.injective.extend_apply]
        rw [show Frobenius.rate o 7 (.prior (.later (.inl a))) = _ from e]
        rw [show (schedule pow).excluded (Sumcheck.Query.prior (.later (.inl a)) :
          Query H GF128 D N s t) = 0 from rfl,free]
        simp [highRate,skipRate,mixRate,Sumcheck.rate,schedule,cost,card_gf128]
        split <;> ring
      · rw [fee _ (by rintro ⟨a,e⟩; cases e)]
        simp only [schedule,highRate,skipRate,Sumcheck.rate,mixRate,cost,add_zero]
        rw [unfiltered _ _ (by exact Fintype.card_pos),card_gf128]
        push_cast; ring
      · rw [fee _ (by rintro ⟨a,e⟩; cases e)]
        simp [highRate,skipRate,mixRate,Sumcheck.rate,cost]
    | packet h =>
      rw [fee _ (by rintro ⟨a,e⟩; cases e)]
      simp [highRate,skipRate,mixRate,Sumcheck.rate,cost]
    | mix x m =>
      rw [fee _ (by rintro ⟨a,e⟩; cases e)]
      simp only [schedule,highRate,skipRate,Sumcheck.rate,mixRate,cost,add_zero,zero_add]
      rw [unfiltered _ _ (by exact Fintype.card_pos),card_gf128]
      push_cast; ring
    | skip k =>
      rw [fee _ (by rintro ⟨a,e⟩; cases e)]
      simp only [schedule,highRate,skipRate,Sumcheck.rate,mixRate,cost,add_zero,zero_add]
      have card : Fintype.card (LaneSkip.Replies gf128Grid.nodes k) = 2^128-64 :=
        (LaneSkip.skip_card gf128Grid.nodes k).trans (by rw [card_gf128])
      apply cancel_filter
      · exact Fintype.card_pos
      · rw [card]; decide
  · rw [fee _ (by rintro ⟨a,e⟩; cases e)]
    simp only [schedule,highRate,skipRate,Sumcheck.rate,mixRate,cost,add_zero,zero_add]
    split
    · apply cancel_filter
      · exact Fintype.card_pos
      · rw [Sumcheck.step_card,card_gf128]; decide
    · exact zero_mul _

end Ironwood.Inner
