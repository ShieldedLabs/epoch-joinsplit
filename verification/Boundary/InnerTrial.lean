import Boundary.MaskedPath

/-! The key contains the entire pad-indexed request. Only a single
work tag and challenge are drawn. Each pad reads the same answer. -/
noncomputable section
namespace Ironwood.Boundary.InnerCheck
open Drift Ironwood.Inner Ironwood.Composition Check
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

abbrev Choice := (y : GF128) → Step y
abbrev State := InnerTape.State
abbrev Msg := SC.Coins GF128
abbrev FState := Frobenius.State Unit GF128 N

private def zeros (A : Type) [Zero A] : (n : ℕ) → Messages A n
  | 0 => ()
  | n+1 => (0,zeros A n)

/-- The zero pad gives the public (ciphertext) interpretation. It sets
the answer type for a single draw shared by all interpretations. -/
def zeroPads : Pads := ⟨0,zeros (GF128 × GF128) 21,0,0,zeros GF128 7⟩

def verifierKey (name : Label) (q : Pads → Question)
    (same : ∀ w, (q w).shape = (q zeroPads).shape) : Masked where
  -- At zero pad the messages are exactly the ones in the proof.
  publicKey := (q zeroPads,name)
  atPad w := (q w,name)
  -- All pads use the same answer type, so no resampling is needed.
  identify w := Equiv.cast (by simp only [Question.sample,same w])

theorem verifierKey_eq_iff {a b : Label} {q r : Pads → Question} {h k} :
    verifierKey a q h = verifierKey b r k ↔ a = b ∧ ∀ w, q w = r w := by
  constructor
  · intro e
    exact ⟨congrArg (fun m => m.publicKey.2) e,fun w => congrArg (fun m => (m.atPad w).1) e⟩
  · rintro ⟨rfl,same⟩
    cases funext same
    rfl

/-- A verifier query has one label and a pad-indexed question. Each pad
must give the same answer type, tag width and exclusions. -/
def draw (name : Label) (q : Pads → Question)
    (same : ∀ w, (q w).shape = (q zeroPads).shape) :
    Check Draw (q zeroPads).shape.1 := do
  let bits := (q zeroPads).shape.2.1
  -- Without work the nonce must be zero. Otherwise the maximum is reserved.
  require ((if bits = 0 then name.2 == 0 else name.2 != 0xffffffffffffffff) = true)
  let raw ← ask (O := Draw) (verifierKey name q same)
  -- A failed work test or an excluded challenge rejects this proof.
  need (Attempts.decode raw)

/-- Every pad sees the same answer type, tag width and exclusions. -/
structure Ticket (A : Type) where
  key : Pads → Question
  answer : ∀ w, A = (key w).shape.1 := by intro; rfl
  sizes : ∀ w, (key w).shape.2 = (key zeroPads).shape.2 := by intro; rfl

namespace Ticket
variable {A X : Type} (q : Ticket A) (name : Label)

abbrev visible := q.key zeroPads

theorem aligned (w : Pads) : q.visible.sample = (q.key w).sample := by
  unfold Question.sample visible
  rw [q.sizes w,← q.answer w,← q.answer zeroPads]

theorem shape (w : Pads) : (q.key w).shape = (q.key zeroPads).shape :=
  Prod.ext ((q.answer w).symm.trans (q.answer zeroPads)) (q.sizes w)

def masked : Masked := verifierKey name q.key q.shape

theorem masked_eq_iff {B : Type} (r : Ticket B) (other : Label) :
    q.masked name = r.masked other ↔ name = other ∧ ∀ w, q.key w = r.key w :=
  verifierKey_eq_iff

def draw : Check Draw A :=
  cast (congrArg (Check Draw) (q.answer zeroPads).symm) (InnerCheck.draw name q.key q.shape)

private theorem pass_cast {A B : Type} (e : A = B) (l : History) (p : Check Draw A) (v : B) :
    Pass l (cast (congrArg (Check Draw) e) p) v ↔ ∃ a, Pass l p a ∧ cast e a = v := by
  subst B
  simp

theorem uniform (w : Pads) : A = Clear (q.key w).localKey :=
  (q.answer w).trans (congrArg Prod.fst (q.key w).spec)

private theorem decode_cast {U V : Type} {b c d e : ℕ} (h : U = V) (hb : b = c) (hd : d = e)
    (eq : Attempts.Trial U b d = Attempts.Trial V c e) (r : Attempts.Trial U b d) :
    Attempts.decode (cast eq r) = (Attempts.decode r).map (cast h) := by
  subst V c e
  simp only [cast_eq]
  cases Attempts.decode r <;> rfl

theorem follows {l : History} {a : A} (ok : Pass l (q.draw name) a) (t : InnerTape)
    (same : ∀ w, cast (q.uniform w) a = t.oracle (q.key w).localKey)
    (k : ∀ w, Clear (q.key w).localKey → X) :
    Follows t l (fun w => .query (q.key w).localKey (fun y => .done (k w y))) [name] := by
  rw [draw,pass_cast (q.answer zeroPads).symm] at ok
  obtain ⟨v,ok,rfl⟩ := ok
  simp only [InnerCheck.draw,pass_bind,pass_require,pass_ask,pass_need] at ok
  obtain ⟨_,legal,r,hit,dec⟩ := ok
  refine Plays.step (q.masked name) r name hit (fun _ => rfl) ?_
    (fun w => t.oracle (q.key w).localKey) ?_ (fun w y => .done (k w y)) (Plays.done _)
  · intro w
    change Attempts.legal tags (q.key w).localKey name = true
    have e := (q.sizes w).symm.trans (congrArg Prod.snd (q.key w).spec)
    unfold Attempts.legal
    rw [← show q.visible.shape.2.1 = tags.bits (q.key w).localKey from congrArg Prod.fst e]
    exact legal
  · intro w
    have e := (q.sizes w).symm.trans (congrArg Prod.snd (q.key w).spec)
    have eq := decode_cast ((q.answer zeroPads).symm.trans (q.uniform w))
      (congrArg Prod.fst e) (congrArg Prod.snd e)
      ((q.aligned w).trans ((q.key w).trial name)) r
    erw [dec,Option.map_some] at eq
    change Attempts.decode (cast ((q.key w).trial name) (cast (q.aligned w) r)) = _
    erw [cast_cast]
    exact eq.trans (congrArg some (by simpa only [cast_cast] using same w))

end Ticket

def packet : Ticket (High GF128 10 4) where
  key _ := .packet

def packetPoint (h : High GF128 10 4) := Fin.append (Fin.append monbijouFriendlyPt h.2) h.1

def skip (h : High GF128 10 4) (c : Pads) : Ticket Skip where
  key w := .skip (packetPoint h) (c.unmask w).skip

def step {n : ℕ} (x : Pads → State (n+1)) (m : Pads → Msg (n+1))
    (same : ∀ w, (x w).y = (x zeroPads).y) : Ticket (Step ((x zeroPads).y 0)) where
  key w := .step n (x w) (m w).1
  answer w := congrArg (fun f => Step (f 0)) (same w).symm

def mix (x : Pads → State 0) (c : Pads) : Ticket (Ironwood.BinaryR1CS.Mix GF128) where
  key w := .mix (x w) ((c.unmask w).a,(c.unmask w).b)

def frob {n : ℕ} (x : Pads → FState (n+1)) (m : Pads → Messages GF128 (n+1)) : Ticket GF128 where
  key w := .frob n (x w) (m w).1

end Ironwood.Boundary.InnerCheck
