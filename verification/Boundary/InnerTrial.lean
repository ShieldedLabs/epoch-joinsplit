import Boundary.MaskedPath

/-! The key contains the entire pad-indexed request. Only a single
work tag and challenge are drawn. Each pad reads the same answer. -/
noncomputable section
namespace Ironwood.Boundary.RSM3.InnerCheck
open DriftLab Ironwood.Inner Ironwood.Composition Check
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

abbrev Question := InnerTape.Request
abbrev Step (y : GF128) := {r : GF128 // Sumcheck.eqWeight y r ≠ 0}
abbrev Choice := (y : GF128) → Step y
abbrev State := InnerTape.State
abbrev Msg := SC.Coins GF128
abbrev FState := Frobenius.State Unit GF128 N
abbrev Skip := {z : GF128 // ∀ i, z ≠ LaneSkip.lane gf128Grid.nodes i}

private def zeros (A : Type) [Zero A] : (n : ℕ) → Messages A n
  | 0 => ()
  | n+1 => (0,zeros A n)

/-- The zero pad gives the public (ciphertext) interpretation. It sets
the answer type for a single draw shared by all interpretations. -/
def zeroPads : Pads := ⟨0,zeros (GF128 × GF128) 21,0,0,zeros GF128 7⟩

/-- One public answer type A must work for every pad. All four
conditions are checked by reduction except the sumcheck point, whose
independence is proved at each step. -/
structure Ticket (A : Type) where
  key : Pads → Question
  uniform : ∀ w, A = Clear (key w) := by intro; rfl
  bits : ∀ w, tags.bits (key w) = tags.bits (key zeroPads) := by intro; rfl
  excluded : ∀ w, tags.excluded (key w) = tags.excluded (key zeroPads) := by intro; rfl
  fee : ∀ w, cost work (key w) = cost work (key zeroPads) := by intro; rfl

namespace Ticket
variable {A X : Type} (q : Ticket A) (name : Label)

abbrev visible := q.key zeroPads

theorem answer : A = Clear q.visible := q.uniform zeroPads

theorem aligned (w : Pads) : Trial (q.visible,name) = Trial (q.key w,name) := by
  change Attempts.Trial (Clear q.visible) (tags.bits q.visible) (tags.excluded q.visible) =
    Attempts.Trial (Clear (q.key w)) (tags.bits (q.key w)) (tags.excluded (q.key w))
  rw [q.bits w,q.excluded w,← q.answer,← q.uniform w]

def masked : Masked where
  publicKey := (q.visible,name)
  clear w := (q.key w,name)
  read w := Equiv.cast (q.aligned name w)
  same w := by
    unfold Composition.fee
    rw [price_eq,price_eq]
    exact q.fee w

/-- Oracle reuse depends only on the label and the requests. The
answer type, conversions and cost proofs add no hidden key material. -/
theorem masked_eq_iff {B : Type} (r : Ticket B) (other : Label) :
    q.masked name = r.masked other ↔ name = other ∧ ∀ w, q.key w = r.key w := by
  constructor
  · intro h
    exact ⟨congrArg (fun m => m.publicKey.2) h,
      fun w => congrArg (fun m => (m.clear w).1) h⟩
  · rintro ⟨rfl,same⟩
    have eq : A = B := (q.answer.trans (congrArg Clear (same zeroPads))).trans r.answer.symm
    subst B
    have : q = r := by
      cases q
      cases r
      cases funext same
      rfl
    rw [this]

def draw : Check Draw A := do
  require (Attempts.legal tags q.visible name = true)
  let raw ← ask (O := Draw) (q.masked name)
  let a ← need (Attempts.decode (A := Clear q.visible) (b := tags.bits q.visible)
    (d := tags.excluded q.visible) raw)
  pure (cast q.answer.symm a)

private theorem decode_cast {U V : Type} {b c d e : ℕ} (h : U = V) (hb : b = c) (hd : d = e)
    (eq : Attempts.Trial U b d = Attempts.Trial V c e) (r : Attempts.Trial U b d) :
    Attempts.decode (cast eq r) = (Attempts.decode r).map (cast h) := by
  subst V c e
  simp only [cast_eq]
  cases Attempts.decode r <;> rfl

theorem follows {l : History} {a : A} (ok : Pass l (q.draw name) a) (t : InnerTape)
    (same : ∀ w, cast (q.uniform w) a = t.oracle (q.key w))
    (k : ∀ w, Clear (q.key w) → X) :
    Follows t l (fun w => .query (q.key w) (fun y => .done (k w y))) [name] := by
  simp only [draw,pass_bind,pass_require,pass_ask,pass_need,pass_pure] at ok
  obtain ⟨_,legal,r,hit,v,dec,rfl⟩ := ok
  refine Plays.step (q.masked name) r name hit (fun _ => rfl) ?_
    (fun w => t.oracle (q.key w)) ?_ (fun w y => .done (k w y)) (Plays.done _)
  · intro w
    change Attempts.legal tags (q.key w) name = true
    simpa only [Attempts.legal,q.bits] using legal
  · intro w
    have eq := decode_cast (q.answer.symm.trans (q.uniform w)) (q.bits w).symm
      (q.excluded w).symm (q.aligned name w) r
    rw [dec,Option.map_some] at eq
    exact eq.trans (congrArg some (by simpa only [cast_cast] using same w))

end Ticket

def packet : Ticket (High GF128 10 4) where
  key _ := .prior (.later (.inr (.inl ())))

def skip (h : High GF128 10 4) (c : Pads) : Ticket Skip where
  key w := .prior (.skip (((),full gf128FriendlyPrefix h),(c.unmask w).skip))

def step {n : ℕ} (x : Pads → State (n+1)) (m : Pads → Msg (n+1))
    (same : ∀ w, (x w).y = (x zeroPads).y) : Ticket (Step ((x zeroPads).y 0)) where
  key w := .step n (x w,(m w).1)
  uniform w := congrArg (fun f => Step (f 0)) (same w).symm

def mix (x : Pads → State 0) (c : Pads) : Ticket (R1CS.Mix GF128) where
  key w := .prior (.mix (x w) ((c.unmask w).a,(c.unmask w).b))

def frob {n : ℕ} (x : Pads → FState (n+1)) (m : Pads → Messages GF128 (n+1)) : Ticket GF128 where
  key w := .prior (.later (.inl ⟨n,x w,(m w).1⟩))

end Ironwood.Boundary.RSM3.InnerCheck
