import Review.RankRefusal
import Review.Publication
import Review.PriorCharge

/-! Run the public release procedure once. Its missing mass at each
identifier returns a refusal on the prior oracle. The observer can
choose all sender inputs using the answers obtained before the attempt. -/
noncomputable section
namespace Review.Prefix.Rank
open DriftLab Ironwood Boundary OuterProof Fields Finset Privacy.RS Composition
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw
attribute [local irreducible] Review.prove Attempt.prove InnerSender.send independent
variable (x : Security.Public) (p : Placement.Checked) (after : Follow)
    {C : R1CS.ChipCircuit} (dims : Dimensions C) (w : R1CS.Witness C.numWords)
variable (parent : Privacy.Trees.Parent)

variable (kernel : Certified C) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)

include covers sat in
theorem fromCache (h : Online.Log) {q : ℕ} (prior : Cache h q)
    (size : h.length + q ≤ 2^63) (cap : ∀ d out, Reference.maxCalls (after d out) ≤ q) :
    |executed x p (guarded after) kernel.dimensions w h -
      simulate x p after kernel.dimensions h parent| ≤ (h.length : ℝ) / 2^256 + 3560 / 2^128 := by
  have yes := releasedAt x p after w kernel covers sat parent h prior (fun d a => cap d (some a))
  have no := erasedBound x p h w kernel covers sat after parent prior
    (fun d => (Nat.add_le_add_left (cap d none) _).trans size)
  have law := center x p after kernel.dimensions w h
  unfold simulate
  rw [expect_add_distrib]
  simp only [sub_mul,one_mul,expect_sub_distrib]
  rw [abs_le] at yes no ⊢
  constructor <;> linarith only [law,yes.1,yes.2,no.1,no.2]

include covers sat in
theorem privacy (cap : ∀ d out, Reference.maxCalls (after d out) ≤ 2^63) :
    |observation x p (guarded after) kernel.dimensions w -
      simulate x p after kernel.dimensions [] parent| ≤ 3560 / 2^128 := by
  have le := fromCache x p after w parent kernel covers sat [] Cache.empty (by simp) cap
  simp only [List.length_nil,Nat.cast_zero,zero_div,zero_add] at le
  exact le

include covers sat in
theorem adaptive {A : Type} (start : Algo Online.Oracle A) (observe : A → Follow)
    (budget : ∀ d out, Reference.maxCalls (start.bind fun a => observe a d out) ≤ 2^63) :
    |session x p kernel.dimensions w start observe -
      simulate x p (fun d out => start.bind fun a => observe a d out) kernel.dimensions [] parent| ≤
        3560 / 2^128 := by
  rw [delay]
  exact privacy x p _ w parent kernel covers sat budget

private theorem realUnit (h : Online.Log) :
    executed x p after dims w h ∈ Set.Icc (0:ℝ) 1 := by
  have mean {Y : Type} [Fintype Y] [Nonempty Y] {f : Y → ℝ}
      (ok : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) : (𝔼 y, f y) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨expect_nonneg fun y _ => (ok y).1,expect_le univ_nonempty fun y _ => (ok y).2⟩
  unfold executed
  iterate 3 apply mean; intro _
  exact (boundedDraws _ _ _ (fun _ _ =>
    (boundedDraws _ _ _ (by intro _ b; cases b <;> simp)).1)).1

theorem adaptiveInputs {A : Type} (start : Algo Online.Oracle A)
    (place : A → Placement.Checked) (input : A → Security.Public)
    (wit : A → R1CS.Witness C.numWords) (observe : A → Follow)
    (fits : ∀ a, Placement.covers (place a).data C)
    (valid : ∀ a, C.Satisfies
      (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize (input a)) (wit a))
    (q : ℕ) (budget : Reference.maxCalls start + q ≤ 2^63)
    (cap : ∀ a d out, Reference.maxCalls (observe a d out) ≤ q) :
    |RecoveryObserver.view kernel.dimensions start place input wit (fun a => guarded (observe a)) Algo.expect -
      start.expect [] (fun l a => simulate (input a) (place a) (observe a) kernel.dimensions l parent)| ≤
        3561 / 2^128 := by
  let real := fun l a => executed (input a) (place a) (guarded (observe a)) kernel.dimensions (wit a) l
  let ideal := fun l a => simulate (input a) (place a) (observe a) kernel.dimensions l parent
  let ε := (2:ℝ)^63 / 2^256 + 3560 / 2^128
  refine (priorCharge start real ideal le_rfl (ε := ε) (by unfold ε; positivity) ?_ ?_).trans ?_
  · intro l clean len a safe
    have size := (Nat.add_le_add_right len q).trans budget
    have sub : (Online.raw l).length ≤ l.length := List.length_filterMap_le _ _
    have prior : Cache l q :=
      ⟨Outer.Family.clean l clean .raw,safe,(Nat.add_le_add_right sub q).trans size⟩
    refine (fromCache _ _ _ _ parent kernel (fits a) (valid a) l prior size (cap a)).trans ?_
    have le : (l.length : ℝ) ≤ 2^63 := by exact_mod_cast (show l.length ≤ 2^63 by omega)
    exact add_le_add_left (div_le_div_of_nonneg_right le (by positivity)) _
  · intro l a
    have r := realUnit (input a) (place a) (guarded (observe a)) kernel.dimensions (wit a) l
    have s := normalized (input a) (place a) (observe a) kernel.dimensions l parent
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ s.1).trans r.2,(sub_le_self _ r.1).trans s.2⟩
  · have le : (Reference.maxCalls start : ℝ) ≤ 2^63 :=
      by exact_mod_cast (show Reference.maxCalls start ≤ 2^63 by omega)
    have fee : Raw.fee (Reference.maxCalls start) ≤ Raw.fee (2^63) := by
      unfold Raw.fee
      push_cast
      norm_num only [Nat.cast_ofNat] at le
      gcongr
    exact (add_le_add_right fee ε).trans (by norm_num [ε,Raw.fee])

theorem guarantees {C : R1CS.ChipCircuit} (cert : Certified C) :
    Guarantees cert.dimensions cert.certificate.publicSize := by
  refine ⟨fun p x w fits ok => acceptance x p w cert fits ok,
    fun x p d h parent => probability x p cert.dimensions h parent d,
    fun x p after h parent => normalized x p after cert.dimensions h parent,?_⟩
  intro A start place input wit observe fits valid q budget cap parent
  exact adaptiveInputs parent cert start place input wit observe fits valid q budget cap

end Review.Prefix.Rank
