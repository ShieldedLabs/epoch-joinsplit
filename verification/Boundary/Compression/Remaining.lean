import Security.Verifier
import Boundary.Compression.EngineRun

/-! Acceptance on the raw oracle implies a successful deterministic
engine replay and the ordered entry trace, with no ideal-log premise. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Machine
open Drift Security FieldStream Speculation Ironwood.Inner
open Ironwood.Composition (InnerTape)
open Verifier.Recovery (Frame)
open scoped Classical
set_option maxHeartbeats 820000
set_option maxRecDepth 5400

variable (d : Digest) (x : Public) (f : Channel.Table)
    (circ : Public → Composition.Circuit) (finish : Tail) (u : Security.Setup)
    (seed : Security.Setup → Digest)

theorem limits (cap : Tail.Bounded finish u) :
    VerifierLimits (verifier circ finish seed) u := Tail.limits cap (seed u) circ

attribute [local irreducible] Forward.Reads Front.game Tagged.body Crossing.game
theorem parsed {m l : RawLog} {π : Proof}
    (play : Drift.Table.play f (Raw.program (Tail.raw finish u x d circ π)) m = (l,true)) :
    ∃ a, Verifier.Recovery.parse (Entry.words x) π = some a ∧
      Drift.Table.play f (Raw.program (Front.game d x a (circ x) (Tail.invoke finish u x a))) m =
        (l,true) := by
  unfold Tail.raw at play
  split at play
  · cases (show false = true from congrArg Prod.snd play)
  · exact ⟨_,by assumption,play⟩

theorem implements : Implements (reader circ finish seed) (seed u)
    (verifier circ finish seed) u := by
  intro f m l x π ok run
  let d := seed u
  obtain ⟨a,parse,play⟩ := parsed d x f circ finish u run
  obtain ⟨tag,body⟩ := Front.enters d x a (circ x) f m ok play
  have cut := Tagged.initial_log body
  have read := Forward.body_read f a (Bridge.resume f (Front.child d x a f)) (Front.high d x a f)
  unfold Forward.Reads at read
  obtain ⟨cv,t,p,seen,prior,bridge,_⟩ := read (Channel.consistent _ ok _) body
  let c := Front.input a (circ x) cv t
  obtain ⟨active,small,zero,valid,last⟩ := Crossing.accepted (a := c) prior bridge
  have good : Sampling.Consistent f (Crossing.fourth c f p) := Channel.consistent _
    (Channel.consistent _ (Channel.consistent _ (Channel.consistent _ prior _) _) _) _
  obtain ⟨z,_,done⟩ := Tail.consumed (finish := finish) (u := u)
    (input := data d x a f circ cv t) good last
  exact ⟨_,verified d x a f circ cv t (finish := finish) (u := u) (z := z)
    parse tag seen ⟨active,small,zero,valid⟩ done,cut⟩

end Ironwood.Boundary.Simulator.Flow.Machine


/-! The remaining callback starts after alpha. All entry, inner,
response, mixing and mask lookups are already determined. -/
namespace Ironwood.Boundary.Simulator.Flow.Machine
open Drift Security FieldStream Speculation Ironwood.Inner
open Ironwood.Composition (InnerTape)
open Verifier.Recovery (Frame Interpretation Trace familyStamp)
open scoped Classical
set_option maxHeartbeats 780000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 6200

variable (circ : Public → Composition.Circuit) (layout : Public → Composition.Layout)
    (finish : Tail) (u : Security.Setup) (seed : Security.Setup → Digest) (cont : Outer)

def Close (g : Context) (input : Input) (z : Online.Exits) (o : Online.Transcript) :=
  o.a = g.stamp ∧ o.first.1 = g.pin.values ∧
  o.claim = (layout input.statement).claim (circ input.statement) input.batch input.alpha ∧
  o.accepts (setup u o.a) g.ideal ∧
  ∀ col, Ironwood.Outer.Terminal.reconstruct o.z o.last.1 = some col → z = o.exits col

def Sound :=
  ∀ (g : Context) (input : Input) (p : RawLog) (z : Online.Exits),
    g.domain = seed u → g.start = driver circ cont → g.raw.length < 2^128 →
    g.stamp.root = input.commitment.digest → g.stamp.state.2 = input.commitment.basis → g.pin = input.pin →
    (Ironwood.Outer.Family.slice g.ideal (.first g.stamp)).lookup .entry = some g.pin.points →
    Live g input.cv (cont input.statement g.stamp g.pin input.batch input.alpha) →
    Sampling.Consistent g.table p →
    Drift.Table.play g.table (Raw.program (finish u input)) p =
      (g.raw,some (input.remaining.size,z)) →
    ∃ o, Close circ layout u g input z o

def model (p : Online.EntryPin) (x : Public) (a : Frame) (bs : Sequence.Blocks) (t : InnerTape)
    (o : Online.Transcript) : Interpretation State :=
  {stamp := fun _ => o.a.state
   points := fun _ => p.points
   plan := fun _ => t.plan (circ x) (Tagged.pads a)
   labels := fun _ => bs.labels
   outer := fun _ => o}

variable {circ layout finish u seed cont}

theorem agreement {g : Context} {x : Public} {a : Frame} {bs : Sequence.Blocks}
    {t : InnerTape} {o : Online.Transcript} {z : Online.Exits}
    (stamp_eq : g.stamp = branch g.table g.domain x a.commitment g.raw)
    (pin_eq : g.pin = pin (Front.here g.domain x a g.table) a.answers)
    (closed : Close circ layout u g (data g.domain x a g.table circ (finalCV g.table bs) t) z o) :
    let c := Front.crossed x a g circ bs t
    let tr := record g.domain x a g.table circ (finalCV g.table bs) t z
    Verifier.Recovery.transcript
      (interpretation g.domain g.table g.raw x tr (model circ g.pin x a bs t o))
      (circ x) (layout x) tr =
    ⟨o,g.pin.points,bs.labels,Crossing.v c g.table,a.nonce,(Crossing.result c g.table).2⟩ := by
  intro c tr
  obtain ⟨stamp,first,claim,_,_⟩ := closed
  have values : Verifier.Recovery.value ∘ tr.weights =
      Crossing.w c g.table ∘ Weights.slot := by
    funext j
    exact Commitment.LaneCodec.bits.symm_apply_apply _
  have batchEq : (⟨⟨t.plan (circ x) (Tagged.pads a),Verifier.Recovery.value tr.u,
      Verifier.Recovery.value a.x,Verifier.Recovery.value a.y⟩,Verifier.Recovery.value tr.a,
      Verifier.Recovery.value tr.d,Privacy.Mask.scatter (Verifier.Recovery.value ∘ tr.weights),
      Verifier.Recovery.value a.mu⟩ : Composition.Batch) = Crossing.v c g.table := by
    rw [values,Crossing.v,Privacy.Mask.Weights.place_eq]
    simp only [tr,record,Verifier.Recovery.value,Equiv.symm_apply_apply]
    rfl
  have alphaEq : Verifier.Recovery.value tr.alpha = (Crossing.result c g.table).2 :=
    Commitment.LaneCodec.bits.symm_apply_apply _
  have stamp' : familyStamp (branch g.table g.domain x a.commitment g.raw).state a.commitment.digest = o.a :=
    (stamp.trans stamp_eq).symm
  have first' : (fun j => Verifier.Recovery.value (a.answers j)) = o.first.1 := by
    rw [first,pin_eq]; rfl
  have pts : points g.table g.domain x a.commitment = g.pin.points := by rw [pin_eq]; rfl
  change o.claim = (layout x).claim (circ x) (Crossing.v c g.table) (Crossing.result c g.table).2 at claim
  simp only [Verifier.Recovery.transcript,interpretation,model]
  change Composition.Transcript.mk { o with
    a := (familyStamp (branch g.table g.domain x a.commitment g.raw).state a.commitment.digest)
    claim := (layout x).claim (circ x) _ (Verifier.Recovery.value tr.alpha)
    first := (fun i => Verifier.Recovery.value (a.answers i),o.first.2) }
    (points g.table g.domain x a.commitment) bs.labels _ a.nonce (Verifier.Recovery.value tr.alpha) = _
  erw [batchEq,alphaEq,stamp',first',pts,← claim]

end Ironwood.Boundary.Simulator.Flow.Machine
