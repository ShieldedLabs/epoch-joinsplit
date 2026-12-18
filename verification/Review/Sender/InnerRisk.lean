import Review.Sender.InnerSearch

/-! Every masked question has at most 256 work tags and 64 excluded
answers. Even a single admissible answer suffices to bound exhaustion
of the legal nonce space, independently of the masked messages. -/
noncomputable section
namespace Review.InnerSender
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 350000
open Finset Sender
attribute [local irreducible] Finset.expect List.finRange

private theorem fraction (n b d : ℕ) (pos : 0 < n) (bits : b ≤ 8) (excluded : d ≤ 64) :
    1 / 16640 ≤ Attempts.fraction n b d := by
  unfold Attempts.fraction
  have tags : (2:ℝ)^b ≤ 256 := by
    exact_mod_cast (show (2:ℕ)^b ≤ 256 from Nat.pow_le_pow_right (by decide) bits)
  have small : (d:ℝ) ≤ 64 := by exact_mod_cast excluded
  have large : (1:ℝ) ≤ n := by exact_mod_cast pos
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

private theorem sameChance {X : Type} {s t : Fintype X} {P Q : X → Prop}
    (eq : ∀ x, P x ↔ Q x) : @Coding.chance X s P = @Coding.chance X t Q := by
  rw [Subsingleton.elim s t,funext (fun x => propext (eq x))]

private theorem success (q : Question) [inst : Fintype q.sample] :
    1 / 16640 ≤ Coding.chance (fun r : q.sample => (Attempts.decode r).isSome) := by
  let : Fintype q.shape.1 := by rw [q.spec]; infer_instance
  let : Nonempty q.shape.1 := by rw [q.spec]; infer_instance
  have law := Attempts.trial_mean (A := q.shape.1) q.shape.2.1 q.shape.2.2 (fun _ => True)
  rw [show Coding.chance (fun _ : q.shape.1 => True) = 1 by simp [Coding.chance],one_mul] at law
  refine (fraction (Fintype.card q.shape.1) q.shape.2.1 q.shape.2.2 Fintype.card_pos
    (by cases q <;> simp [Question.shape]) (by cases q <;> simp [Question.shape])).trans ?_
  rw [← law]
  apply le_of_eq
  apply sameChance
  intro r
  cases h : Attempts.decode r <;> simp [Attempts.exceptional,h]

variable {A : Type} (q : Ticket A) (i : Fin 31) (pay : Nonce × A → ℝ)
  {b : ℝ} (pos : 0 ≤ b) (cap : ∀ y, pay y ≤ b)

include pos cap in
private theorem cost (ids : List Nonce) :
    risk (search q i ids) pay ≤ risk.miss 16640 ids.length + b := by
  induction ids with
  | nil => simpa [risk,search,mean,risk.miss]
  | cons j ids ih =>
    let m := risk.miss 16640 ids.length
    have nonneg : 0 ≤ m := risk.miss_nonneg _ _
    unfold risk
    rw [search,mean]
    let win (r : Draw (q.masked (tag i j))) :=
      if (Attempts.decode r).isSome then (1:ℝ) else 0
    refine le_trans (b := 𝔼 r, (m + b - win r * m)) ?_ ?_
    · apply expect_le_expect
      intro r _
      unfold win
      cases h : Attempts.decode r with
      | none => simpa only [Option.isSome_none,Bool.false_eq_true,ite_false,zero_mul,sub_zero] using! ih
      | some x =>
        simp only [mean,Option.elim_some,Option.isSome_some,ite_true,one_mul,add_sub_cancel_left]
        exact cap _
    rw [expect_sub_distrib,Fintype.expect_const,← expect_mul,List.length_cons,risk.miss,pow_succ]
    have ok : 1 / 16640 ≤ 𝔼 r, win r := by
      refine (success (q.masked (tag i j)).publicKey.1
        (inst := inferInstanceAs (Fintype (Draw (q.masked (tag i j)))))).trans ?_
      unfold Coding.chance
      apply expect_le_expect
      intro r _
      unfold win
      split <;> exact le_rfl
    change m + b - _ * m ≤ m * _ + b
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ok nonneg]

include pos cap in
theorem bound : risk (seek q i) pay ≤ unitLoss + b :=
  (cost q i pay pos cap (List.finRange _)).trans
    (add_le_add_left (searchLoss (by rw [List.length_finRange]; decide)) _)

end Review.InnerSender
