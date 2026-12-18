import Review.Commitment.Masking
import Privacy.Query

/-! The public outer challenge experiment with the sender's block
compression oracle. A fixed challenge plan determines the openings,
but the observer may issue arbitrary adaptive compression queries. -/
noncomputable section
namespace Review.Forest
open Drift Ironwood Privacy.RS Privacy.RS.Concrete Finset
open Drift.Probability (Draw)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

private theorem inRange {Q : Type} {O : Q → Type} [DecidableEq Q]
    [∀ k, Fintype (O k)] [∀ k, Nonempty (O k)] (g : Algo O Bool) (l : Log O) :
    (g.expect l fun _ yes => if yes then (1:ℝ) else 0) ∈ Set.Icc (0:ℝ) 1 := by
  induction g generalizing l with
  | done y => cases y <;> simp [Algo.expect]
  | query k next ih =>
    rw [Algo.expect]
    split
    · exact ih _ _
    · exact ⟨expect_nonneg fun y _ => (ih y _).1,
        expect_le univ_nonempty fun y _ => (ih y _).2⟩

private theorem unit {I : Type} [Fintype I] [Nonempty I]
    (a : ℝ) (b : I → ℝ) (lo : a ∈ Set.Icc (0:ℝ) 1) (hi : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :
    |a - (𝔼 i, b i)| ≤ 1 := by
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (expect_nonneg fun i _ => (hi i).1)).trans lo.2,
    (sub_le_self _ lo.1).trans (expect_le univ_nonempty fun i _ => (hi i).2)⟩

variable (h : Commitment.History) (o : Query.Sender) (c : Claim) (abort : ℝ) (x : Composition.Word)
  (D : Query.Draws Query.OOD.count → Observe View)

def advantage :=
  let draws := Draw.uniform (Query.Draws Query.OOD.count)
  let tape := fun z => (o.plan c z).tape
  |draws.mean (fun z => if o.release c z then masked h (tape z) (D z) x else abort) -
   draws.mean (fun z => if o.release c z then fromPublic h (tape z) (D z) c.dummy else abort)|

theorem maskedUnit {Y : Type} [AddCommGroup Y] [Module F Y]
    (p : Tape Y) (observe : Observe Y) (y : Composition.Word) :
    |masked h p observe x - fromPublic h p observe y| ≤ 1 := by
  unfold masked fromPublic
  apply Tape.average
  intro m
  unfold actual ideal
  exact unit _ _ (inRange _ _) (fun _ => inRange _ _)

theorem privacy (clean : h.Clean) (safe : Commitment.Safe Commitment.LaneCodec.iv h)
    (valid : ∀ m, c.claim.holds (x + scatter m))
    {q : ℕ} (cap : ∀ z, Limited q (D z)) :
    advantage h o c abort x D ≤ error (h.length + q) + 13 * ((2:ℝ)^19 / 2^256) := by
  have solves (m) : c.lhs (x + scatter m) = c.rhs := (Outer.Equation.claim_iff c _).mp (valid m)
  have clear : c.lhs x = c.rhs := by simpa using solves 0
  have free (m) : c.lhs (scatter m) = 0 := by
    have h := solves m
    rw [map_add,clear] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  refine le_trans ?_ (add_le_add_right (o.exception c free) (error (h.length + q)))
  unfold advantage
  refine Plan.compareRelease _ _ _ _ _ _ (positive (h.length + q)) ?_ ?_
  · exact fun _ => maskedUnit h _ _ _ _
  intro z ok
  refine between h _ _ _ _ clean safe ok.leaves ?_ (cap z)
  obtain ⟨m,hm⟩ := ok.fields (x - c.dummy) (by rw [map_sub,clear,c.solves x clear,sub_self])
  rw [map_sub] at hm
  exact ⟨m,hm⟩

theorem budget {q : ℕ} (cap : q ≤ 2^63) :
    error q + 13 * ((2:ℝ)^19 / 2^256) < 1 / 2^128 := by
  have mono : error q ≤ error (2^63) := by
    unfold error Raw.fee
    gcongr
  exact lt_of_le_of_lt (add_le_add_left mono _) (by
    unfold error Raw.fee
    rw [show (384:ℕ) = 256 + 128 by decide,pow_add]
    norm_num)

theorem outerFrom (clean : h.Clean) (safe : Commitment.Safe Commitment.LaneCodec.iv h)
    (valid : ∀ m, c.claim.holds (x + scatter m))
    {q : ℕ} (cap : ∀ z, Limited q (D z)) (queries : h.length + q ≤ 2^63) :
    advantage h o c abort x D < 1 / 2^128 := by
  have bound := privacy h o c abort x D clean safe valid cap
  generalize advantage h o c abort x D = gain at bound ⊢
  exact bound.trans_lt (budget queries)

theorem safeNil (iv : FiatShamir.Blake3.Digest) : Commitment.Safe iv [] := by
  simp [Commitment.Safe,Chain.failed]

attribute [local irreducible] advantage
theorem outerPrivacy (valid : ∀ m, c.claim.holds (x + scatter m))
    {q : ℕ} (cap : ∀ z, Limited q (D z)) (queries : q ≤ 2^63) :
    advantage [] o c abort x D < 1 / 2^128 := by
  have bound := outerFrom [] o c abort x D .empty (safeNil _) valid cap (by simpa using queries)
  exact bound

open Commitment Outer Review.OuterProof

/-- All three commitments on the actual public plan, including unopened
positions, are the sender's raw oracle programs for these input tables. -/
theorem commitments (z : Query.Draws Query.OOD.count) :
    let p := o.plan c z
    Boundary.scope .raw (realTree p.tape.first x LaneCodec.first) =
      commit (s := First.schedule) (n := 4) 0 rfl (encoded First.schedule x) ∧
    Boundary.scope .raw (realTree p.tape.middle x LaneCodec.second) =
      commit (s := Second.schedule) (n := 4) 1 rfl (encoded Second.schedule (p.middle x)) ∧
    Boundary.scope .raw (realTree p.tape.last x LaneCodec.third) =
      commit (s := Third.schedule) (n := 8) 2 rfl (encoded Third.schedule (p.last x)) := by
  let p := o.plan c z
  exact ⟨realCommit x p p.first Plan.start (fun u => u.2.1) (fun _ => rfl)
      (by decide) (by decide) rfl 0 (n := 4) rfl,
    realCommit x p p.second p.middle (fun u => u.2.2.1) (fun _ => rfl)
      (by decide) (by decide) rfl 1 (n := 4) rfl,
    realCommit x p p.third p.last (fun u => u.2.2.2.1) (fun _ => rfl)
      (by decide) (by decide) rfl 2 (n := 8) rfl⟩

end Review.Forest
