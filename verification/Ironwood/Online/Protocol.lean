module
public import Ironwood.Online.Replay
import Mathlib.Tactic.Linarith

/-! A transcript records the verifier's intermediate states. Its three
roots can be picked after arbitrary oracle interaction. The verifier
checks each transition. The extractor follows the same path backwards. -/
@[expose] public section
noncomputable section
namespace Ironwood.Online
open DriftLab Outer Outer.Family Commitment Inner Binary Folding
open Routes (Closed)
open scoped Classical

structure Transcript where
  a : Stamp
  b : Stamp
  c : Stamp
  claim : Binary.Sum GF128 First.shape.m First.shape.depth
  first : (Fin First.shape.anchors → GF128) × Wire.Rounds GF128 First.shape First.shape.depth
  second : LinkMessage Second.shape
  third : LinkMessage Third.shape
  last : Terminal.Message GF128
  open₁ : Disclosure First.schedule
  open₂ : Disclosure Second.schedule
  open₃ : Opening GF128 Third.schedule
  x : State GF128 First.shape 0
  y : State GF128 Second.shape 0
  z : State GF128 Third.shape 0

namespace Transcript
variable (s : Setup) (l : Log) (t : Transcript)

abbrev log₁ := slice l (.first t.a)
abbrev log₂ := slice l (.second t.a t.b)
abbrev log₃ := slice l (.third t.a t.b t.c)
abbrev log₄ := slice l (.terminal t.a t.b t.c)

def replay (u : First.schedule.Word GF128) (v : Second.schedule.Word GF128)
    (w : Third.schedule.Word GF128) : Prop :=
  ((First.stage (s.first.encode) u Closed).reduce
    t.claim t.first).replay (t.log₁ l) = some t.x ∧
  Linked (RS.firstLink u v s.first s.second)
    LaneCodec.first t.a (raw l) (t.log₂ l) t.x t.second t.open₁ t.y ∧
  Linked (RS.secondLink v w s.second)
    LaneCodec.second t.b (raw l) (t.log₃ l) t.y t.third t.open₂ t.z ∧
  ClosedOut l t.a t.b t.c t.z t.last t.open₃

/-- Only the extractor needs partial words. Verification can erase all three. -/
def accepts := t.replay s l (fun _ => none) (fun _ => none) (fun _ => none)

theorem independent (u : First.schedule.Word GF128) (v : Second.schedule.Word GF128)
    (w : Third.schedule.Word GF128) : t.accepts s l ↔ t.replay s l u v w := by
  unfold accepts replay
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))
  · have eq := public_stage (q := First.shape) Closed
      (First.view (s.first.encode) (fun _ => none))
      (First.view (s.first.encode) u)
      (First.schedule.ambiguous (s.first.encode) (fun _ => none))
      (First.schedule.ambiguous (s.first.encode) u)
    exact iff_of_eq (congrArg (fun r => (r t.claim t.first).replay (t.log₁ l) = some t.x) eq)
  · apply linked_congr <;> rfl
  · apply linked_congr <;> rfl

def back₃ :=
  (finish l t.c).extract (t.log₄ l) t.z t.last ()

def back₂ :=
  (t.back₃ l).bind (((right s l t.b t.c).through Closed).extract (t.log₃ l) t.y t.third)

def back₁ :=
  (t.back₂ s l).bind (((left s l t.a t.b).through Closed).extract (t.log₂ l) t.x t.second)

def extract :=
  (t.back₁ s l).bind ((Online.start s l t.a).extract (t.log₁ l) t.claim t.first)

def recovered : Prop :=
  ∃ w, t.extract s l = some w ∧ (RS.entryView (one l t.a) s.first).valid t.claim w

/-- The candidate depends on the frozen root and the entry transcript
alone. In particular, neither the linear claim nor a fold is an input. -/
theorem pinned {w} (found : t.extract s l = some w) :
    ∃ p, (t.log₁ l).lookup .entry = some p ∧
      (Pin.mk p t.first.1).candidate (RS.entryView (one l t.a) s.first) = some w := by
  obtain ⟨_,_,stage⟩ := Option.bind_eq_some_iff.mp found
  exact First.schedule.pinned (s.first.encode) (one l t.a) Closed
    First.certificate (t.log₁ l) (x := t.claim) (m := t.first) stage

variable {codes : Codes}

def bill (ok : ∀ a, Valid (codes a)) :=
  let v := (book ok).balance l
  v (.first t.a) + (v (.second t.a t.b) + (v (.third t.a t.b t.c) + v (.terminal t.a t.b t.c)))

private theorem telescope {a b c d e u v w z : ℝ}
    (h₁ : b - a ≤ u) (h₂ : c - b ≤ v) (h₃ : d - c ≤ w) (h₄ : e - d ≤ z) :
    e - a ≤ u + (v + (w + z)) := by linarith

/-- Once authentication has justified all scalar reads, cancellation
    uses the actual downstream witness at each of the three boundaries. -/
theorem covered (ok : ∀ a, Valid (codes a)) (safe : Commitment.Safe LaneCodec.iv (raw l))
    (small : hits l < 1) (pass : t.accepts (codes t.a) l) (bad : ¬t.recovered (codes t.a) l) :
    1 ≤ t.bill l ok := by
  let s := codes t.a
  have reads (p : Schedule) (fmt : Layout (Cube p.shape.depth GF128)) (iv : fmt.iv = LaneCodec.iv)
      (d : Stamp) : Reads p fmt (raw l) d.root ((root l d).word fmt p.logN) := by
    obtain ⟨cut,fixed⟩ := fixed l safe small d.root
    apply reads_of_openings
    intro proof run i x opened
    exact Proof.recover fmt (iv.symm ▸ safe) cut fixed run opened
  obtain ⟨first,second,third,last⟩ :=
    (t.independent s l (one l t.a) (two l t.b) (three l t.c)).mp pass
  have step₂ := linked_replay (reads First.schedule LaneCodec.first rfl t.a) second
  have step₃ := linked_replay (reads Second.schedule LaneCodec.second rfl t.b) third
  have step₄ := closed_replay (reads Third.schedule LaneCodec.third rfl t.c) last
  -- Each proof is evaluated at the witness recovered from its successor.
  have h₁ := (RS.first_sound Closed (one l t.a) s.first
    (ok t.a).first).choose_spec (t.log₁ l) _ _ _ first (t.back₁ s l)
  have h₂ := (RS.firstLink_sound Closed (one l t.a) (two l t.b)
    s.first s.second (ok t.a).second).choose_spec (t.log₂ l) _ _ _ step₂ (t.back₂ s l)
  have h₃ := (RS.secondLink_sound Closed (two l t.b) (three l t.c)
    s.second).choose_spec (t.log₃ l) _ _ _ step₃ (t.back₃ l)
  have h₄ := (RS.terminal_account Closed (three l t.c)).choose_spec
    (t.log₄ l) _ _ _ step₄ (some ())
  -- Acceptance has value one. Failed extraction has value zero.
  have combined := telescope h₁ h₂ h₃ h₄
  simp only [Boundary.output,Boundary.input] at combined
  rw [ite_eq_left (by simp),ite_eq_right (by exact bad),sub_zero] at combined
  exact combined

end Transcript
end Ironwood.Online
