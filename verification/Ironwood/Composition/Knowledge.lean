module
public import Ironwood.Composition.Accounts
public import Ironwood.Composition.Claim

/-! One ideal experiment for the entire reduction. Read acceptance in
protocol order and extraction in reverse. The only shared private object
is the first table, selected before the inner or bridge trial it explains. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open DriftLab Ironwood.Inner Outer Outer.Family Online Finset
open scoped Classical

structure Transcript where
  outer : Online.Transcript
  points : Pins GF128 First.shape
  labels : List Attempts.Label
  batch : Batch
  nonce : UInt32
  alpha : GF128

variable (s : Setup) (I : Circuit) (L : Layout) (l : Online.Log)

namespace Transcript
variable (t : Transcript)

def pin : EntryPin := ⟨t.points,t.outer.first.1⟩
abbrev innerKey := Context.inner t.outer.a t.pin
abbrev bridgeKey := Context.bridge t.outer.a t.pin

structure Accepts : Prop where
  entry : (t.outer.log₁ l).lookup .entry = some t.points
  inner : Replays I (slice l t.innerKey) t.batch.response.plan t.labels
  bridge : Passed (slice l t.bridgeKey) t.batch t.nonce t.alpha
  claim : t.outer.claim = L.claim I t.batch t.alpha
  outer : t.outer.accepts s l

def extract : Option Packed :=
  (t.outer.extract s l).map (L.words I)

def Recovered := ∃ w, t.extract s I L l = some w ∧ Solves I w

/-- The extractor works backwards, but its answer agrees with the
opening used to price the first trial, even for out-of-order guesses. -/
theorem same_table (pass : t.Accepts s I L l) {u : Word}
    (found : t.outer.extract s l = some u) : candidate s l t.outer.a t.pin = u := by
  obtain ⟨p,hit,pick⟩ := t.outer.pinned s l found
  rw [pass.entry] at hit
  cases hit
  exact congrArg (fun x : Option Word => x.getD 0) pick

variable {s} {codes : Codes}

/-- Fix the instance at the first trial of this branch. The final proof
may select the branch after seeing every answer. -/
theorem recoverAt (f : Adaptive.Policy) (ok : ∀ a, Valid (codes a))
    (small : (Adaptive.account f ok).value l < 1) :
    let z := Adaptive.selectAt f l t.outer.a t.pin
    Layout.Public z.1 → t.Accepts (codes t.outer.a) z.1 z.2 l → t.Recovered (codes t.outer.a) z.1 z.2 l := by
  intro z publicInput pass
  have outer : t.outer.recovered (codes t.outer.a) l := by
    by_contra miss
    have paid := Online.pays l ok ⟨t.outer,pass.outer,miss⟩
    exact small.not_ge (le_add_of_le_of_nonneg paid ((book f codes).combined.nonneg l))
  have localBound (i : Context) : (book f codes).balance l i < 1 :=
    lt_of_le_of_lt (Online.single _ _ i)
      (lt_of_le_of_lt (le_add_of_nonneg_left ((Online.account ok).nonneg l)) small)
  obtain ⟨u,found,valid⟩ := outer
  have hi := localBound t.innerKey
  have hb := localBound t.bridgeKey
  -- Both local proofs now refer to exactly the recovered table.
  have same := t.same_table (codes t.outer.a) z.1 z.2 l pass found
  simp only [Book.balance,book,localAt,innerKey,bridgeKey,Adaptive.selectAt,same] at hi hb
  -- Undo the mask, response batching and pad expansion, in that order.
  have holds : (z.2.claim z.1 t.batch t.alpha).holds u := pass.claim ▸ valid.1
  have final := (z.2.claim_iff z.1 t.batch t.alpha u).mp holds
  have dot := Composition.bridge (z.2.opening z.1 u) pass.bridge final hb
  refine ⟨z.2.words z.1 u,by rw [extract,found]; rfl,?_⟩
  exact circuit z.1 _ _ pass.inner (z.2.publicHolds z.1 u publicInput) dot hi

theorem recover (ok : Valid s) (publicInput : Layout.Public I) (pass : t.Accepts s I L l)
    (small : (account I L ok).value l < 1) : t.Recovered s I L l := by
  exact t.recoverAt (codes := fun _ => s) l (fun _ _ _ => (I,L)) (fun _ => ok) small publicInput pass

end Transcript

namespace Adaptive
variable (f : Policy) {s}

def FailureAt (codes : Codes) (h : Online.Log) :=
  ∃ t : Transcript,
    let z := selectAt f h t.outer.a t.pin
    Layout.Public z.1 ∧ t.Accepts (codes t.outer.a) z.1 z.2 h ∧ ¬t.Recovered (codes t.outer.a) z.1 z.2 h

/-- A reduction may use commitment safety on the same event as extraction.
The raw collision and late guess terms are each charged once. -/
theorem controlAt {codes : Codes} (ok : ∀ a, Valid (codes a)) {bad : Online.Log → Prop}
    (cover : ∀ h, Commitment.Safe Commitment.LaneCodec.iv (raw h) → hits h < 1 →
      bad h → FailureAt f codes h) {X : Type} (p : Algo Online.Oracle X) :
    p.prob (fun h _ => bad h) ≤ p.expect [] (fun h _ => bound h) := by
  have paid (h) (event : bad h) : 1 ≤ (Adaptive.account f ok).value h := by
    apply le_of_not_gt
    intro small
    have low : (Online.account ok).value h < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_right ((book f codes).combined.nonneg h)) small
    obtain ⟨safe,early⟩ := Online.safe_of_small h ok low
    obtain ⟨t,pub,pass,miss⟩ := cover h safe early event
    exact miss (t.recoverAt h f ok small pub pass)
  have zero : Book.total Online.charge [] + exposure [] + Book.total charge [] = 0 := by
    rw [Online.empty,Composition.empty,add_zero]
  simpa only [costs] using Online.control (Adaptive.account f ok) zero paid p

abbrev Failure (s : Setup) := FailureAt f (fun _ => s)

theorem control (ok : Valid s) {bad : Online.Log → Prop}
    (cover : ∀ h, Commitment.Safe Commitment.LaneCodec.iv (raw h) → hits h < 1 →
      bad h → Failure f s h) {X : Type} (p : Algo Online.Oracle X) :
    p.prob (fun h _ => bad h) ≤ p.expect [] (fun h _ => bound h) :=
  controlAt f (codes := fun _ => s) (fun _ => ok) cover p

theorem knowledge (ok : Valid s) {X : Type} (p : Algo Online.Oracle X) :
    p.prob (fun h _ => Failure f s h) ≤ p.expect [] (fun h _ => bound h) :=
  control f ok (fun _ _ _ => id) p

end Adaptive

def Failure := ∃ t : Transcript, t.Accepts s I L l ∧ ¬t.Recovered s I L l

variable {s} {codes : Codes}

/-- Fixed instances are constant policies. The program can still select its
proof after seeing every answer. -/
theorem knowledge (ok : Valid s) (pub : Layout.Public I) {X : Type} (p : Algo Online.Oracle X) :
    p.prob (fun h _ => Failure s I L h) ≤ p.expect [] (fun h _ => bound h) := by
  refine le_trans (p.prob_le_of_replay ?_) (Adaptive.knowledge (fun _ _ _ => (I,L)) ok p)
  rintro h _ _ ⟨t,pass,miss⟩
  exact ⟨t,pub,pass,miss⟩

end Ironwood.Composition
