module
public import Ironwood.Online.Protocol
public import Ironwood.Online.Setup
import Mathlib.Algebra.BigOperators.Field

/-! One failure event for the whole adaptive experiment. Even after
seeing the final log, the prover cannot pick an accepted transcript
for which the backwards extractor fails, except at the stated cost. -/
@[expose] public section
noncomputable section
namespace Ironwood.Online
open DriftLab Outer Outer.Family Inner Commitment Finset
open scoped Classical BigOperators

/-- Only the outer stages have a flat charge. -/
def count (l : Log) (c : Context) : ℕ :=
  match c with
  | .inner .. | .bridge .. | .raw => 0
  | _ => (slice l c).length

def attempts (l : Log) := ∑ c ∈ univ.erase Context.raw, count l c

def bound (l : Log) :=
  (attempts l : ℝ) / 2^128 + Commitment.cost (raw l) + exposure l

private theorem flat {Q : Type} {O : Q → Type} (f : Q → ℝ)
    (h : ∀ i, f i = 1 / q GF128) (l : DriftLab.Log O) :
    DriftLab.Log.weightedCount f l = (l.length : ℝ) / 2^128 := by
  induction l with
  | nil => simp [DriftLab.Log.weightedCount]
  | cons e l ih =>
    rw [DriftLab.Log.weightedCount,List.map_cons,List.sum_cons,h]
    unfold DriftLab.Log.weightedCount at ih
    rw [ih,List.length_cons,Nat.cast_add,Nat.cast_one,add_div,add_comm]
    simp only [q,card_gf128,Nat.cast_pow,Nat.cast_ofNat]

private theorem split_sum {C : Type} [Fintype C] (c : C) (f g : C → ℝ)
    (h : ∀ i, i ≠ c → f i = g i) :
    ∑ i, f i = (∑ i ∈ univ.erase c, g i) + f c := by
  rw [← add_sum_erase _ _ (mem_univ c), add_comm]
  exact congrArg (· + f c) (sum_congr rfl fun i hi => h i (mem_erase.mp hi).1)

theorem single {C : Type} [Fintype C] {K : C → Type} {O : ∀ i, K i → Type}
    [∀ i, DecidableEq (K i)] [∀ i j, Fintype (O i j)] [∀ i j, Nonempty (O i j)]
    {cost : ∀ i, DriftLab.Log (O i) → ℝ} (b : Book cost) (l : Family.History O) (i : C) :
    b.balance l i ≤ b.combined.value l :=
  single_le_sum (f := b.balance l) (fun j _ => (b.localAt l j).nonneg (slice l j)) (mem_univ i)

theorem accounting (l : Log) :
    Book.total charge l + exposure l = bound l := by
  unfold bound Book.total attempts
  rw [Nat.cast_sum,Finset.sum_div]
  apply congrArg (· + exposure l)
  refine split_sum Context.raw (fun i => charge i (slice l i))
    (fun i => (count l i : ℝ) / 2^128) ?_
  intro i ne
  cases i with
  | raw => contradiction
  | inner | bridge => change (0 : ℝ) = (↑(0 : ℕ) : ℝ) / 2^128; rw [Nat.cast_zero,zero_div]
  | first =>
    apply flat Outer.price
    intro k
    rw [Outer.price_eq]
    cases k <;> first | rfl | contradiction
  | second | third =>
    apply flat Link.rate
    intro k
    rw [Link.rate_eq]
    cases k with
    | outside d => cases d <;> first | rfl | contradiction
    | _ => rfl
  | terminal =>
    apply flat Terminal.rate
    rintro (k | d)
    · rfl
    · contradiction

variable {codes : Codes} (ok : ∀ a, Valid (codes a))

def account (ok : ∀ a, Valid (codes a)) := (book ok).combined.add guesses

theorem bill_le (l : Log) (t : Transcript) (ok : ∀ a, Valid (codes a)) :
    t.bill l ok ≤ (book ok).combined.value l := by
  let path : Finset Context := {.first t.a,.second t.a t.b,.third t.a t.b t.c,.terminal t.a t.b t.c}
  have sub : ∑ i ∈ path, (book ok).balance l i ≤ ∑ i, (book ok).balance l i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ((book ok).localAt l i).nonneg (slice l i))
  simpa [path,Transcript.bill,Book.combined] using sub

def FailureAt (codes : Codes) (l : Log) :=
  ∃ t : Transcript, t.accepts (codes t.a) l ∧ ¬t.recovered (codes t.a) l

abbrev Failure (s : Setup) := FailureAt (fun _ => s)

/-- Below one unit the same account protects all raw reads and exposed roots. -/
theorem safe_of_small (l : Log) (ok : ∀ a, Valid (codes a)) (small : (account ok).value l < 1) :
    Commitment.Safe LaneCodec.iv (raw l) ∧ hits l < 1 := by
  have low : (book ok).combined.value l < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (hits_nonneg l)) small
  refine ⟨?_,lt_of_le_of_lt (le_add_of_nonneg_left ((book ok).combined.nonneg l)) small⟩
  by_contra broken
  apply low.not_ge
  apply le_trans _ (single (book ok) l Context.raw)
  change 1 ≤ if Commitment.Safe LaneCodec.iv (raw l) then (0 : ℝ) else 1
  rw [ite_eq_right broken]

theorem pays (l : Log) (ok : ∀ a, Valid (codes a)) (bad : FailureAt codes l) : 1 ≤ (account ok).value l := by
  obtain ⟨t,pass,miss⟩ := bad
  apply le_of_not_gt
  intro small
  obtain ⟨safe,early⟩ := safe_of_small l ok small
  exact small.not_ge (le_add_of_le_of_nonneg
    ((t.covered l ok safe early pass miss).trans (bill_le l t ok)) (hits_nonneg l))

theorem empty : Book.total charge [] + exposure [] = 0 := by
  have each (i : Context) : charge i (slice [] i) = 0 := by
    cases i <;> simp [charge,slice,Commitment.cost,DriftLab.Log.weightedCount]
  simp [Book.total,each,exposure,DriftLab.Log.sumFresh]

theorem control {f : Log → ℝ} (a : Allowance f) (zero : f [] = 0)
    {bad : Log → Prop} (cover : ∀ l, bad l → 1 ≤ a.value l) {X : Type} (p : Algo Oracle X) :
    p.prob (fun l _ => bad l) ≤ p.expect [] (fun l _ => f l) := by
  have h := driftBound a.drift p
  simp only [Allowance.empty,zero_add,zero,sub_zero] at h
  refine le_trans (p.expect_mono _ _ _ ?_) h
  intro l _
  split
  · exact cover l (by assumption)
  · exact a.nonneg l

include ok in
theorem knowledgeAt_of_safe {bad : Log → Prop}
    (cover : ∀ l, Commitment.Safe LaneCodec.iv (raw l) → hits l < 1 → bad l → FailureAt codes l)
    {X : Type} (p : Algo Oracle X) :
    p.prob (fun l _ => bad l) ≤ p.expect [] (fun l _ => bound l) := by
  have paid (l : Log) (event : bad l) : 1 ≤ (account ok).value l := by
    apply le_of_not_gt
    intro small
    obtain ⟨safe,early⟩ := safe_of_small l ok small
    exact small.not_ge (pays l ok (cover l safe early event))
  simpa only [accounting] using control (account ok) empty paid p

variable {s : Setup}

theorem knowledge_of_safe (ok : Valid s) {bad : Log → Prop}
    (cover : ∀ l, Commitment.Safe LaneCodec.iv (raw l) → hits l < 1 → bad l → Failure s l)
    {X : Type} (p : Algo Oracle X) :
    p.prob (fun l _ => bad l) ≤ p.expect [] (fun l _ => bound l) :=
  knowledgeAt_of_safe (codes := fun _ => s) (fun _ => ok) cover p

theorem knowledge (ok : Valid s) {X : Type} (p : Algo Oracle X) :
    p.prob (fun l _ => Failure s l) ≤ p.expect [] (fun l _ => bound l) := by
  exact knowledge_of_safe ok (fun _ _ _ => id) p

end Ironwood.Online
