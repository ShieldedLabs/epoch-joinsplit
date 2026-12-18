import Boundary.Compression.Tail

noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Tail
open Drift Security FieldStream Ironwood.Inner Speculation
open Verifier.Recovery (Frame)
open scoped Classical
set_option maxHeartbeats 260000
set_option maxRecDepth 4000

variable {finish : Tail} {u : Setup} {x : Public} {a : Frame}
theorem fits {π : Proof} (parsed : Verifier.Recovery.parse (Entry.words x) π = some a) :
    π.size ≤ 83576 ∧ a.tailBytes.size ≤ 83576 := by
  simp only [Verifier.Recovery.parse,Bind.bind,Option.bind_eq_some_iff] at parsed
  obtain ⟨_,_,_,size,tail⟩ := parsed
  simp only [guard] at size
  split at size <;> [skip; contradiction]
  rename_i lim
  split at tail
  · obtain rfl := Option.some.inj tail
    refine ⟨lim.1,?_⟩
    dsimp only
    rw [ByteArray.size_extract]
    exact (Nat.sub_le _ _).trans ((min_le_right _ _).trans lim.1)
  · contradiction

attribute [local irreducible] Front.game Front.chain

theorem limits (bound : Bounded finish u) (d : Digest) (circ : Public → Composition.Circuit)
    (x : Public) (π : Proof) :
    (raw finish u x d circ π).within verifierCalls ∧
    (π.size > 83576 → raw finish u x d circ π = .done false) := by
  unfold raw
  split
  · exact ⟨trivial,fun _ => rfl⟩
  rename_i frame parsed
  obtain ⟨small,rest⟩ := fits parsed
  refine ⟨?_,fun bad => False.elim (by omega)⟩
  rw [show verifierCalls = 743+(verifierCalls-743) by decide]
  refine Front.within _ _ _ _ ?_
  intro p t cv v alpha
  unfold invoke
  have cap := bound ⟨x,frame.commitment,Simulator.pin p frame.answers,cv,v,alpha,frame.tailBytes⟩ rest
  have done (z : Output) : (consume frame.tailBytes.size z).within 0 := by
    cases z <;> trivial
  exact Front.chain_cost cap done

variable {f : Channel.Table} {m l : RawLog}

theorem read {X : Type} (p : Game X) (ok : Sampling.Consistent f m) :
    (Drift.Table.play f (Raw.program p) m).2 = (Drift.Table.play f (Raw.program p) []).2 := by
  have fixed (p : Game X) : ∀ h j, Sampling.Consistent f h → Sampling.Consistent f j →
      (Drift.Table.play f (Raw.program p) h).2 = (Drift.Table.play f (Raw.program p) j).2 := by
    induction p with
    | done => intros; rfl
    | ask k next ih =>
      intro h j left right
      rw [Sampling.ask f _ _ _ left,Sampling.ask f _ _ _ right]
      exact ih _ _ _ (Sampling.kept f left _) (Sampling.kept f right _)
  exact fixed p _ _ ok (by intro k y hit; contradiction)

theorem consumed {input : Input} (ok : Sampling.Consistent f m)
    (run : Drift.Table.play f (Raw.program (Front.chain (consume input.remaining.size)
      (finish u input))) m = (l,true)) :
    ∃ z, Drift.Table.play f (Raw.program (finish u input)) m = (l,some (input.remaining.size,z)) ∧
      (Drift.Table.play f (Raw.program (finish u input)) []).2 = some (input.remaining.size,z) := by
  rw [Front.chain_play] at run
  rw [← read _ ok]
  generalize Drift.Table.play f (Raw.program (finish u input)) m = p at run ⊢
  obtain ⟨r,_|⟨n,z⟩⟩ := p
  · cases (show false = true from congrArg Prod.snd run)
  have h : (r,(n == input.remaining.size)) = (l,true) := run
  obtain ⟨rfl,eq⟩ := Prod.mk.inj h
  obtain rfl := eq_of_beq eq
  exact ⟨z,rfl,rfl⟩

end Ironwood.Boundary.Simulator.Flow.Tail


/-! Deterministic public replay for the engine interface. The entry
transition stages the pending answers before the first nonce is read.
Subsequent phases use only their own incoming messages. -/
namespace Ironwood.Boundary.Simulator.Flow.Machine
open Drift Security FieldStream Speculation Ironwood.Inner Ironwood.Privacy
open Verifier.Recovery (Frame Engine Trace)
open Ironwood.Commitment
open scoped Classical
set_option maxHeartbeats 680000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 6000

def publicInput (xs : List UInt64) : Public :=
  R1CS.Circuit.JoinSplit.Public.unpack fun i => (xs[i.val]?.getD 0).toBitVec

theorem unpack (x : Public) : publicInput (Entry.words x) = x := by
  refine Eq.trans (congrArg R1CS.Circuit.JoinSplit.Public.unpack ?_)
    (R1CS.Circuit.JoinSplit.Public.unpack_pack x)
  funext i
  rw [Entry.words,List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact i.isLt),
    List.getElem_ofFn]
  rfl

structure Initial where
  x : Public
  commitment : Verifier.Recovery.FirstCommitment
  pin : Online.EntryPin

inductive State
  | entered (a : Initial) (cv : Digest) (values : Entry.Values)
  | planned (a : Initial) (cv : Digest) (z : Composition.Plan)
  | response (a : Initial) (cv : Digest) (z : Composition.Plan) (u : GF128)
  | mixed (a : Initial) (cv : Digest) (v : Composition.Response) (ad : GF128 × GF128)
  | weighted (a : Initial) (cv : Digest) (v : Composition.Response) (ad : GF128 × GF128)
      (w : Composition.Word)
  | ready (a : Initial) (cv : Digest) (v : Composition.Batch) (alpha : GF128)
  | done (z : Online.Exits)
  | invalid

variable (domain : Digest) (circ : Public → Composition.Circuit) (f : Channel.Table)

def enter (xs : List UInt64) (r : Verifier.Recovery.FirstCommitment) (v : Entry.Values) : Option State :=
  let x := publicInput xs
  let a := Initial.mk x r (pin (points f domain x r) v)
  some (.entered a (Entry.childPath f domain x r v).1 v)

def inner : State → Tagged.Cipher → Tagged.Work → Option State
  | .entered a cv values,c,ns =>
    let b := (cv,Entry.lastBlock values ((ns 0).toBitVec.setWidth 64))
    let z := stream f b 4
    if (Verifier.Query.eight (z 0) 7).val < 2^59 then
      let m := Tagged.decode c
      (Forward.decode f (Bridge.resume f b) (Entry.innerSplit z).2.2.1 m ns).map
        fun p => .planned a p.1 (p.2.plan (circ a.x) m)
    else none
  | _,_,_ => none

def respond : State → Option (BitVec 128 × State)
  | .planned a cv z =>
    let b := Bridge.respond cv
    let u := (Bridge.responseSplit (stream f b 0)).1
    some (LaneCodec.bits u,.response a (Bridge.resume f b) z u)
  | _ => none

def mix : State → BitVec 128 → BitVec 128 → Option (BitVec 128 × BitVec 128 × State)
  | .response a cv z u,x,y =>
    let b := (cv,Bridge.pair (Verifier.Recovery.value x) (Verifier.Recovery.value y))
    let ad := (Bridge.mixingSplit (stream f b 0)).1
    some (LaneCodec.bits ad.1,LaneCodec.bits ad.2,.mixed a (Bridge.resume f b)
      ⟨z,u,Verifier.Recovery.value x,Verifier.Recovery.value y⟩ ad)
  | _,_,_ => none

def weights : State → (Mask.Addresses 16 4 13 → BitVec 128) × State
  | .mixed a cv v ad =>
    let b := Bridge.respond cv
    let w := (Bridge.weightsSplit (stream f b 674)).1
    (LaneCodec.bits ∘ w ∘ Weights.slot,.weighted a (Bridge.resume f b) v ad (Weights.place w))
  | _ => (fun _ => 0,.invalid)

def mask : State → BitVec 128 → UInt32 → Option (UInt8 × BitVec 128 × State)
  | .weighted a cv v ad w,mu,i =>
    if i.toNat ≥ 2^16 then none else
    let b := (cv,Bridge.last (Verifier.Recovery.value mu) (i.toBitVec.setWidth 64))
    let z := (Bridge.alphaSplit (stream f b 0)).1
    some (UInt8.ofNat z.1.val,LaneCodec.bits z.2,.ready a (Bridge.resume f b)
      ⟨v,ad.1,ad.2,w,Verifier.Recovery.value mu⟩ z.2)
  | _,_,_ => none

variable (finish : Tail) (u : Setup)

def exit : State → ByteArray → Option (ℕ × State)
  | .ready a cv v alpha,π =>
    (Drift.Table.play f (Raw.program (finish u ⟨a.x,a.commitment,a.pin,cv,v,alpha,π⟩)) []).2.map
      (fun p => (p.1,.done p.2))
  | _,_ => none

def engine : Engine State :=
  ⟨enter domain f,inner circ f,respond f,mix f,weights f,mask f,exit f finish u⟩

def verifier (seed : Setup → Digest) : Verify :=
  fun setup x π => Tail.raw finish setup x (seed setup) circ π

def reader (seed : Setup → Digest) : Driver State where
  engine setup t := engine (seed setup) circ t finish setup
  exit
    | .done z => some z
    | _ => none

end Ironwood.Boundary.Simulator.Flow.Machine
