module
public import Ironwood.Composition.Knowledge
public import Ironwood.Privacy.Algebra.Folded
import library.Theorems

/-! The executable boundary for a prepared RSM2 key. Wire order and
challenge order differ. In particular the two responses are physically
before the first root but cannot be observed before the response draw.
The state type is private to the implementation. It can retain deferred
functionals, without materializing the mathematical coefficient vector. -/
@[expose] public section
namespace Ironwood.Verifier.Recovery

abbrev Word := BitVec 128

def little (bytes : ByteArray) (offset width : Nat) (fits : offset + width ≤ bytes.size) : Nat :=
  (List.finRange width).foldr (fun i high => bytes[offset+i.val].toNat + 256 * high) 0

def fieldAt (bytes : ByteArray) (offset : Nat) (fits : offset + 16 ≤ bytes.size) : Word :=
  BitVec.ofNat 128 (little bytes offset 16 fits)

def prefixSize := 4 + 114*16 + 31*2 + 2*16
def tailStart := prefixSize + 32 + 2*16 + 16 + 2

/-- All fixed reads are guarded at once. The sibling count in the
variable part must come from the sampled positions. -/
structure Frame where
  ciphertext : Fin 114 → Word
  nonces : Fin 31 → UInt16
  x : Word
  y : Word
  root : Word × Word
  answers : Fin 2 → Word
  mu : Word
  nonce : UInt32
  tailBytes : ByteArray

def parse (statement : List UInt64) (bytes : ByteArray) : Option Frame := do
  guard (statement.length = 26 ∧ ((statement.head?.getD 0) &&& 1) = 1)
  guard (bytes.size ≤ 83564 ∧ bytes.size % 32 = 83564 % 32)
  guard (bytes.extract 0 4 == "RSM2".toUTF8)
  if h : tailStart ≤ bytes.size then
    have bound : 2004 ≤ bytes.size := h
    let muStart := prefixSize + 32 + 2*16
    return {
      ciphertext := fun i => fieldAt bytes (4 + 16*i.val) (by omega)
      nonces := fun i => UInt16.ofNat (little bytes (4 + 114*16 + 2*i.val) 2 (by omega))
      x := fieldAt bytes (prefixSize - 32) (by unfold prefixSize; omega)
      y := fieldAt bytes (prefixSize - 16) (by unfold prefixSize; omega)
      root := (fieldAt bytes prefixSize (by unfold prefixSize; omega),
        fieldAt bytes (prefixSize + 16) (by unfold prefixSize; omega))
      answers := fun i => fieldAt bytes (prefixSize + 32 + i.val*16) (by unfold prefixSize; omega)
      mu := fieldAt bytes muStart (by unfold muStart prefixSize; omega)
      nonce := UInt32.ofNat (little bytes (muStart + 16) 2 h)
      tailBytes := bytes.extract tailStart bytes.size
    }
  else none

/-- Each operation receives just the messages available at its turn.
The final operation returns the number of bytes it consumed. -/
structure Engine (S : Type) where
  enter : List UInt64 → Word × Word → (Fin 2 → Word) → Option S
  inner : S → (Fin 114 → Word) → (Fin 31 → UInt16) → Option S
  respond : S → Option (Word × S)
  mix : S → Word → Word → Option (Word × Word × S)
  weights : S → (Privacy.Mask.Addresses 16 4 13 → Word) × S
  mask : S → Word → UInt32 → Option (UInt8 × Word × S)
  finish : S → ByteArray → Option (Nat × S)

structure Trace (S : Type) where
  frame : Frame
  entered : S
  plan : S
  u : Word
  a : Word
  d : Word
  weights : Privacy.Mask.Addresses 16 4 13 → Word
  alpha : Word
  exit : S

variable {S : Type}

def verify (e : Engine S) (statement : List UInt64) (bytes : ByteArray) :
    Option (Trace S) := do
  let f ← parse statement bytes
  let entered ← e.enter statement f.root f.answers
  let plan ← e.inner entered f.ciphertext f.nonces
  let (u, state) ← e.respond plan
  guard (u ≠ 0)
  let (a, d, state) ← e.mix state f.x f.y
  let (weights, state) := e.weights state
  let (tag, alpha, state) ← e.mask state f.mu f.nonce
  guard (tag = 0 ∧ alpha ≠ 0)
  let (used, exit) ← e.finish state f.tailBytes
  guard (used = f.tailBytes.size)
  return ⟨f, entered, plan, u, a, d, weights, alpha, exit⟩

theorem checked {e : Engine S} {statement bytes} {t : Trace S}
    (run : verify e statement bytes = some t) :
    parse statement bytes = some t.frame ∧ t.u ≠ 0 ∧ t.alpha ≠ 0 ∧
      ∃ s s', e.mask s t.frame.mu t.frame.nonce = some (0,t.alpha,s') ∧
        e.finish s' t.frame.tailBytes = some (t.frame.tailBytes.size,t.exit) := by
  simp only [verify, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,guard] at run
  obtain ⟨f,hf,_,_,_,_,⟨u,_⟩,_,_,hu,_,_,⟨tag,a,c⟩,hm,_,ha,⟨n,_⟩,he,_,hn,rfl⟩ := run
  split at hu <;> [skip; contradiction]
  split at ha <;> [skip; contradiction]
  split at hn <;> [skip; contradiction]
  rename_i nz valid consumed
  obtain ⟨rfl,active⟩ := valid
  exact ⟨hf,nz,active,_,_,hm,by rw [← consumed]; exact he⟩

noncomputable section
open DriftLab Ironwood.Inner Ironwood.Composition Ironwood.Online Ironwood.Outer.Family
open scoped Classical

private theorem word_zero : Commitment.LaneCodec.bits 0 = 0 := by
  have z : (Coding.First.wordEquiv.symm 0).val = 0 := by
    have e : Coding.First.wordEquiv 0 = 0 := gf64FromU64_zero
    rw [← e, Equiv.symm_apply_apply]
    rfl
  apply BitVec.eq_of_toNat_eq
  rw [Commitment.LaneCodec.bits_value]
  simp [Commitment.LaneCodec.halves,z]

/-- Only used in the proof. The executable verifier need never construct
a dense claim, a table of pads, or an ideal log. -/
structure Interpretation (S : Type) where
  stamp : S → Word × Word
  points : S → Outer.Pins GF128 Outer.First.shape
  plan : S → Plan
  labels : S → List Attempts.Label
  outer : S → Online.Transcript

def value := Commitment.LaneCodec.bits.symm

def transcript (m : Interpretation S) (I : Circuit) (L : Layout) (t : Trace S) :
    Composition.Transcript :=
  let response : Response := ⟨m.plan t.plan,value t.u,value t.frame.x,value t.frame.y⟩
  let coefficients : Composition.Word := Privacy.Mask.scatter (value ∘ t.weights)
  let batch : Batch := ⟨response,value t.a,value t.d,coefficients,value t.frame.mu⟩
  let o := m.outer t.exit
  let entry : Stamp := ⟨m.stamp t.entered,t.frame.root⟩
  let outer := { o with
    a := entry
    claim := L.claim I batch (value t.alpha)
    first := (fun i => value (t.frame.answers i),o.first.2) }
  ⟨outer,m.points t.entered,m.labels t.plan,batch,t.frame.nonce,value t.alpha⟩

/-- Remaining obligations for an implementation and its oracle simulation.
All lookups refer to the same final log, including speculative queries. -/
structure Recorded (s : Setup) (I : Circuit) (l : Online.Log)
    (t : Composition.Transcript) : Prop where
  entry : (t.outer.log₁ l).lookup .entry = some t.points
  inner : Replays I (slice l t.innerKey) t.batch.response.plan t.labels
  respond : (slice l t.bridgeKey).lookup (.respond t.batch.response.plan) = some t.batch.response.u
  mix : (slice l t.bridgeKey).lookup (.mix t.batch.response) = some (t.batch.a,t.batch.d)
  mask : (slice l t.bridgeKey).lookup (.mask t.batch t.nonce) = some (0,t.alpha)
  outer : t.outer.accepts s l

private theorem nonzero {x : Word} (h : x ≠ 0) : value x ≠ 0 := by
  intro eq
  apply h
  simpa [value,word_zero] using congrArg Commitment.LaneCodec.bits eq

variable {e : Engine S} {statement : List UInt64} {bytes : ByteArray}
    {s : Setup} {I : Circuit} {L : Layout} {m : Interpretation S} {t : Trace S} {l : Online.Log}

theorem accepts (run : verify e statement bytes = some t)
    (log : Recorded s I l (transcript m I L t)) :
    (transcript m I L t).Accepts s I L l := by
  obtain ⟨_,u,alpha,_⟩ := checked run
  exact ⟨log.entry,log.inner,⟨log.respond,nonzero u,log.mix,log.mask,nonzero alpha⟩,rfl,log.outer⟩

/-- The prepared kernel must interpret *these* 26 limbs as its 13 public
words, least significant bit first. This is separate from oracle replay. -/
structure PublicPrefix (I : Circuit) (statement : List UInt64) : Prop where
  length : I.lastPublic.val + 1 = 13*128
  bits : ∀ j : Fin (N*128), j.val < 13*128 →
    I.publicBits () j = decide ((((statement[j.val/64]?.getD 0) >>> (j.val % 64).toUInt64) &&& 1) = 1)

theorem PublicPrefix.publicInput (input : PublicPrefix I statement)
    (odd : statement.head?.getD 0 &&& 1 = 1) : Layout.Public I := by
  refine ⟨input.length,?_⟩
  rw [input.bits _ (by decide)]
  simpa [List.head?_eq_getElem?] using odd

theorem statement_checked (run : verify e statement bytes = some t) :
    statement.length = 26 ∧ statement.head?.getD 0 &&& 1 = 1 := by
  have parsed := (checked run).1
  simp only [parse,bind,Option.bind_eq_some_iff,_root_.guard] at parsed
  obtain ⟨_,h,_⟩ := parsed
  split at h <;> [skip; contradiction]
  assumption

theorem recover (ok : Valid s) (input : PublicPrefix I statement)
    (run : verify e statement bytes = some t) (log : Recorded s I l (transcript m I L t))
    (small : (Composition.account I L ok).value l < 1) :
    (transcript m I L t).Recovered s I L l :=
  (transcript m I L t).recover I L l ok (input.publicInput (statement_checked run).2)
    (accepts run log) small

/-- For an ideal experiment that includes the verifier's queries, transfer
the existing adaptive knowledge bound to submitted bytes. A proof that the
experiment actually records the implementation's calls is required. -/
theorem knowledge (e : Engine S) (m : Interpretation S) (L : Layout)
    (ok : Valid s) (statement : List UInt64) (input : PublicPrefix I statement)
    (odd : statement.head?.getD 0 &&& 1 = 1)
    (p : Algo Online.Oracle ByteArray)
    (logged : ∀ l bytes, p.replay l = some bytes → ∀ t, verify e statement bytes = some t →
      Recorded s I l (transcript m I L t)) :
    p.prob (fun l bytes => ∃ t, verify e statement bytes = some t ∧
      ¬(transcript m I L t).Recovered s I L l) ≤
      p.expect [] (fun l _ => Composition.bound l) := by
  refine le_trans (p.prob_le_of_replay ?_)
    (Composition.knowledge I L ok (input.publicInput odd) p)
  rintro l bytes replay ⟨t,pass,miss⟩
  exact ⟨_,accepts pass (logged l bytes replay t pass),miss⟩

end
end Ironwood.Verifier.Recovery
