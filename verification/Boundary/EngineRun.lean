import Boundary.Engine

/-! Compose the partial engine transitions without inspecting the
unconsumed proof tail. The last transition checks exact consumption. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Machine
open DriftLab Security FieldStream Speculation Ironwood.Inner Ironwood.Privacy
open Verifier.Recovery (Frame Engine Trace)
open Ironwood.Commitment
open scoped Classical
set_option maxHeartbeats 960000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 6000

private theorem execute {S : Type} {e : Engine S} {xs : List UInt64} {π : Proof}
    {a : Frame} {en z r m w b out : S} {u l h alpha : BitVec 128}
    {weights : Mask.Addresses 16 4 13 → BitVec 128}
    (parse : Verifier.Recovery.parse xs π = some a)
    (entry : e.enter xs a.root a.answers = some en)
    (plan : e.inner en a.ciphertext a.nonces = some z)
    (resp : e.respond z = some (u,r)) (active : u ≠ 0)
    (mix : e.mix r a.x a.y = some (l,h,m))
    (draw : e.weights m = (weights,w))
    (test : e.mask w a.mu a.nonce = some (0,alpha,b)) (nz : alpha ≠ 0)
    (finish : e.finish b a.tailBytes = some (a.tailBytes.size,out)) :
    Verifier.Recovery.verify e xs π = some ⟨a,en,z,u,l,h,weights,alpha,out⟩ := by
  simp only [Verifier.Recovery.verify,parse,bind,Option.bind_some,entry,plan,resp,
    guard,ite_true,mix,draw,test,finish,Option.pure_def]
  rw [ite_eq_left active,ite_eq_left (show True ∧ alpha ≠ 0 from ⟨trivial,nz⟩)]
  rfl

theorem word_active {w : GF128} (active : w ≠ 0) : LaneCodec.bits w ≠ 0 := by
  have zero : LaneCodec.bits 0 = 0 := by
    have z : (Coding.First.wordEquiv.symm 0).val = 0 := by
      have e : Coding.First.wordEquiv 0 = 0 := gf64FromU64_zero
      rw [← e, Equiv.symm_apply_apply]
      rfl
    apply BitVec.eq_of_toNat_eq
    rw [LaneCodec.bits_value]
    simp [LaneCodec.halves,z]
  exact fun h => active (LaneCodec.bits.injective (h.trans zero.symm))

variable (d : Digest) (x : Public) (a : Frame) (f : Channel.Table)
    (circ : Public → Composition.Circuit) (cv : Digest) (t : InnerTape)

def initial : Initial := ⟨x,a.root,pin (Front.here d x a f) a.answers⟩
def entered := State.entered (initial d x a f) (Entry.childPath f d x a.root a.answers).1 a.answers
def planned := State.planned (initial d x a f) cv (t.plan (circ x) (Tagged.pads a))

def record (z : Online.Exits) : Trace State :=
  let c := Front.input a (circ x) cv t
  ⟨a,entered d x a f,planned d x a f circ cv t,LaneCodec.bits (Crossing.u c f),
    LaneCodec.bits (Crossing.ad c f).1,LaneCodec.bits (Crossing.ad c f).2,
    LaneCodec.bits ∘ Crossing.w c f ∘ Weights.slot,LaneCodec.bits (Crossing.result c f).2,.done z⟩

def data : Input :=
  let c := Front.input a (circ x) cv t
  ⟨x,a.root,(initial d x a f).pin,Bridge.resume f (Crossing.trial c f),Crossing.v c f,
    (Crossing.result c f).2,a.tailBytes⟩

theorem check_inner
    (tag : outcome f d x a.root a.answers (Entry.nonce a) = Front.packet d x a f)
    (read : Forward.body f a (Bridge.resume f (Front.child d x a f)) (Front.high d x a f) =
      some (cv,t)) :
    inner circ f (entered d x a f) a.ciphertext a.nonces = some (planned d x a f circ cv t) := by
  have ok : (Verifier.Query.eight (f (key (Front.child d x a f) 0)) 7).val < 2^59 := by
    have h := Entry.frames f d x a.root a.answers (Entry.nonce a)
    dsimp only at h
    rw [ite_eq_right (not_le.mpr ((Entry.nonce_lt a).trans (by decide)))] at h
    rw [outcome,h] at tag
    split at tag
    · assumption
    · contradiction
  rw [entered,inner]
  dsimp only
  erw [ite_eq_left ok]
  change (Forward.body f a (Bridge.resume f (Front.child d x a f))
    (Front.high d x a f)).map _ = _
  rw [read]
  rfl

def Valid (c : Crossing.Input) (f : Channel.Table) :=
  Crossing.u c f ≠ 0 ∧ c.i.toNat < 2^16 ∧ (Crossing.result c f).1 = 0 ∧
    (Crossing.result c f).2 ≠ 0

theorem verified {π : Proof} {finish : Tail} {u : Security.Setup} {z : Online.Exits}
    (parsed : Verifier.Recovery.parse (Entry.words x) π = some a)
    (tag : outcome f d x a.root a.answers (Entry.nonce a) = Front.packet d x a f)
    (read : Forward.body f a (Bridge.resume f (Front.child d x a f)) (Front.high d x a f) =
      some (cv,t))
    (valid : Valid (Front.input a (circ x) cv t) f)
    (last : (Table.play f (Raw.program (finish u (data d x a f circ cv t))) []).2 =
      some (a.tailBytes.size,z)) :
    Verifier.Recovery.verify (engine d circ f finish u) (Entry.words x) π =
      some (record d x a f circ cv t z) := by
  let c := Front.input a (circ x) cv t
  let init := initial d x a f
  let r := State.response init (Bridge.resume f (Crossing.start c)) c.plan (Crossing.u c f)
  let m := State.mixed init (Bridge.resume f (Crossing.j c f)) (Crossing.v c f).response
    (Crossing.ad c f)
  let w := State.weighted init (Bridge.resume f (Crossing.wKey c f)) (Crossing.v c f).response
    (Crossing.ad c f) (Crossing.v c f).weights
  let b := State.ready init (Bridge.resume f (Crossing.trial c f)) (Crossing.v c f)
    (Crossing.result c f).2
  obtain ⟨active,small,zero,nz⟩ := valid
  unfold record
  refine execute (r := r) (m := m) (w := w) (b := b) parsed ?_
    (check_inner d x a f circ cv t tag read) rfl (word_active active) rfl rfl ?_
    (word_active nz) ?_
  · change enter d f (Entry.words x) a.root a.answers = _
    rw [enter,unpack]
    rfl
  · change mask f w a.mu a.nonce = _
    unfold w
    rw [mask,ite_eq_right (not_le.mpr (show a.nonce.toNat < 2^16 from small))]
    have val : UInt8.ofNat (Crossing.result c f).1.val = 0 := by
      rw [show (Crossing.result c f).1 = 0 from zero]
      rfl
    rw [← val]
    rfl
  · change (Table.play f (Raw.program (finish u (data d x a f circ cv t))) []).2.map
      (fun p => (p.1,State.done p.2)) = _
    rw [last]
    rfl

end Ironwood.Boundary.Simulator.Flow.Machine
