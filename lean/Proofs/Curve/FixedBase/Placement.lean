import Proofs.Curve.FixedBase.Witness
import Proofs.Transaction.Assembly.OpeningTransport
import Proofs.Compiler.Witness.Index

namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open PackedAdder Reduction PoseidonProof RecoveryBlake2 TransferInputs CompiledWitness

structure ScalarUse (C : ChipCircuit) (params : Parameters) (width : Nat) (ix : PortIndex) where
  base : Fin 4
  frame : Family C params width base
  writer : FrameWriter frame
  parent : GroupMember C
  inv : Nat
  caller : Nat
  operand : Nat
  active : inv<frame.member.group.invocations
  parentActive : caller<parent.group.invocations
  parentSpace : operand+254≤64*parent.group.body.usedWords
  portSpace : max 255 (sumPin width (count width-1)+509)≤64*frame.member.group.body.usedWords
  pinBound : frame.member.group.body.checkPinBounds
  ports : ∀ k : Fin 255, bound C ix (frame.member.group.pinRef inv (1+k.val))
    (wire parent.group caller (operand+k.val))

def scalarUse? {C params width base} (f : Family C params width base) (writer : FrameWriter f)
    (ix : PortIndex) (use : ChildUse) (operand : Nat) : Option (ScalarUse C params width ix) := do
  let parent ← groupByName C use.parent.body.name
  if h : use.childIndex<f.member.group.invocations ∧ use.parentIndex<parent.group.invocations ∧
      operand+254≤64*parent.group.body.usedWords ∧
      max 255 (sumPin width (count width-1)+509)≤64*f.member.group.body.usedWords ∧
      f.member.group.body.checkPinBounds ∧
      (∀ k : Fin 255, bound C ix (f.member.group.pinRef use.childIndex (1+k.val))
        (wire parent.group use.parentIndex (operand+k.val))=true) then
    let ⟨a,b,c,d,e,ports⟩ := h
    return ⟨base,f,writer,parent,use.childIndex,use.parentIndex,operand,a,b,c,d,e,ports⟩
  else none

def ScalarUse.seed {C params width ix} (u : ScalarUse C params width ix) (W : Witness C.numWords)
    (pin : Nat) := if 0<pin ∧ pin≤255 then u.parent.group.pinVal W u.caller (u.operand+(pin-1)) else true

def ScalarUse.Inputs {C params width ix} (u : ScalarUse C params width ix) (W : Witness C.numWords) :=
  ∀ k : Fin 255, Path.ZeroLane W (ix (equation (u.frame.member.group.pinRef u.inv (1+k.val))
    (wire u.parent.group u.caller (u.operand+k.val))))

structure ScalarUse.Placed {C params width ix} (u : ScalarUse C params width ix) (W : Witness C.numWords) : Prop where
  gates : u.frame.member.group.body.LocalHolds (u.frame.member.group.pinVal W u.inv)
  inputs : u.Inputs W
  values : ∃ raw, FixedFrame u.frame (u.seed W) raw ∧
    TransferPrf.Same u.frame.member.group.body (u.frame.member.group.pinVal W u.inv) raw

theorem ScalarUse.place {C params width ix} (u : ScalarUse C params width ix) {raw} {old W : Witness C.numWords}
    (frame : FixedFrame u.frame (u.seed old) raw)
    (parent : TransferPrf.Same u.parent.group.body (u.parent.group.pinVal W u.caller) (u.parent.group.pinVal old u.caller))
    (child : TransferPrf.Same u.frame.member.group.body (u.frame.member.group.pinVal W u.inv) raw) :
    u.Placed W := by
  have seed : u.seed W=u.seed old := by
    funext pin
    simp only [ScalarUse.seed]
    split
    next h => exact parent _ (by have := u.parentSpace;omega)
    next => rfl
  refine ⟨?_,?_,⟨raw,seed ▸ frame,child⟩⟩
  · intro e
    have same := localEq u.pinBound child
    rw [same .a e,same .b e,same .c e]
    exact frame.gates e
  · intro k
    apply NoteParent.copied (u.ports k)
    have h := (child (1+k.val) (by have := u.portSpace;have := k.isLt;omega)).trans
      (frame.inputs (1+k.val) (by have := k.isLt;omega)).symm
    rw [←seed] at h
    simpa [ScalarUse.seed,k.isLt,show 1+k.val≤255 by omega,wire,eval,ChipGroup.pinVal] using h

theorem ScalarUse.Placed.transport {C params width ix} {u : ScalarUse C params width ix} {old W : Witness C.numWords}
    (h : u.Placed old)
    (parent : TransferPrf.Same u.parent.group.body (u.parent.group.pinVal W u.caller) (u.parent.group.pinVal old u.caller))
    (child : TransferPrf.Same u.frame.member.group.body (u.frame.member.group.pinVal W u.inv) (u.frame.member.group.pinVal old u.inv)) :
    u.Placed W := by
  obtain ⟨raw,localFrame,read⟩ := h.values
  exact u.place localFrame parent (fun k hk => (child k hk).trans (read k hk))

structure ScalarBatch (C : ChipCircuit) (params : Parameters) (width : Nat) (ix : PortIndex) where
  use : Fin 9 → ScalarUse C params width ix
  unique : Function.Injective fun j => ((use j).frame.member.group.wordBase,(use j).inv)
  apart : ∀ i j, (use i).frame.member.group.wordBase≠(use j).parent.group.wordBase

def scalarBatch? {C params width ix} (uses : Array (ScalarUse C params width ix)) : Option (ScalarBatch C params width ix) := do
  if size : uses.size=9 then
    let u (j : Fin 9) := uses[j.val]'(by rw [size];exact j.isLt)
    let unique ← uniqueAddresses? (List.finRange 9) List.mem_finRange (fun j => ((u j).frame.member.group.wordBase,(u j).inv))
    if ok : ∀ i j, (u i).frame.member.group.wordBase≠(u j).parent.group.wordBase then
      return ⟨u,unique.down,ok⟩
  none

theorem ScalarBatch.install {C params width ix pos} (b : ScalarBatch C params width ix)
    (parameters : ParameterCheck.check params width pos) (hw : width=4 ∨ width=8)
    {pub : Witness C.publicWords} (old : Witness C.numWords) (oldPublic : C.toInstance.PublicHolds pub old)
    (words : checkWords C.numWords C.publicWords C.groups.toList) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ (∀ j, (b.use j).Placed W) ∧
      ∀ g∈C.groups.toList, ∀ i<g.invocations, (∀ j, ((b.use j).frame.member.group.wordBase,(b.use j).inv)≠(g.wordBase,i)) →
        ∀ k≤64*g.body.usedWords, g.pinVal W i k=g.pinVal old i k := by
  let localProgram (j : Fin 9) := (b.use j).writer.complete parameters hw ((b.use j).seed old) rfl
  obtain ⟨W,pubOK,read,keep⟩ := installBatch old oldPublic words (List.finRange 9) List.mem_finRange
    (fun j => (b.use j).frame.member.group) (fun j => (b.use j).inv) (fun j => (localProgram j).choose)
    (fun j => (b.use j).frame.member.member) (fun j => (b.use j).active) b.unique
    (fun j => ((localProgram j).choose_spec.inputs 0 (by decide)).symm)
  have unchanged g (hm : g∈C.groups.toList) i (hi : i<g.invocations) (miss : ∀ j, (b.use j).frame.member.group.wordBase≠g.wordBase) :=
    keep g hm i hi (fun j eqn => miss j (congrArg Prod.fst eqn))
  exact ⟨W,pubOK,fun j => (b.use j).place (localProgram j).choose_spec
    (unchanged _ (b.use j).parent.member _ (b.use j).parentActive (b.apart · j)) (read j),keep⟩

def ScalarBatch.ontoOpening? {C params width scalarIndex pos} (b : ScalarBatch C params width scalarIndex)
    (parameters : ParameterCheck.check params width pos) (hw : width=4 ∨ width=8)
    (m : Members C) {hash ports constants} {path : Path.CertifiedPaths C m.groups hash ports constants}
    {prf} {note : GroupMember C} {nd kd cm l ix slots idx}
    (motion : OpeningMotion path prf note.group nd kd cm l ix slots idx) :
    Option (PLift (∀ {s t old}, RecoveryJoinSplit.transferRules RecoveryJoinSplit.Orchard.parameters s t →
      OpeningWitness path prf note.group nd kd cm l ix slots idx s t old →
      ∃ W, OpeningWitness path prf note.group nd kd cm l ix slots idx s t W ∧ (∀ j, (b.use j).Placed W) ∧
      ∀ g∈C.groups.toList, ∀ i<g.invocations, (∀ j, (b.use j).frame.member.group.wordBase≠g.wordBase) →
        ∀ k≤64*g.body.usedWords, g.pinVal W i k=g.pinVal old i k)) := do
  if h : checkWords C.numWords C.publicWords C.groups.toList ∧
      (∀ j, ∀ g∈openingGroups path prf note.group, (b.use j).frame.member.group.wordBase≠g.wordBase) then
    return ⟨by
      intro s t old valid prior
      obtain ⟨W,pub,ready,keep⟩ := b.install parameters hw old prior.1.rest.publicBytes h.1
      have now := motion valid prior pub (fun g hg i hi => keep g (openingMember m path prf note hg) i hi (fun j e => h.2 j g hg (congrArg Prod.fst e)))
      exact ⟨W,now,ready,fun g gm i hi miss => keep g gm i hi (fun j e => miss j (congrArg Prod.fst e))⟩⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
