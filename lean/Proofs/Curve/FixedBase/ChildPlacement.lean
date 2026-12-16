import Proofs.Curve.FixedBase.Steps

namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open PackedAdder PoseidonProof RecoveryBlake2 CompiledWitness PositionalPorts
open RecoveryJoinSplit.PallasGroup (forget_onCurve)
open RecoveryJoinSplit.PointAddition (coordinates)

abbrev WindowJob (width : Nat) := Fin 9 × Fin (count width-1)
abbrev Children (C : ChipCircuit) := (cached : Bool) → WindowChild C cached

private def window {width} (j : WindowJob width) : Fin (count width) :=
  ⟨j.2.val+1,by have := j.2.isLt;omega⟩
def cached {width} (j : WindowJob width) := decide (resultBits width (window j).val=765)
def allJobs (width : Nat) : List (WindowJob width) :=
  (List.finRange 9).flatMap fun j => (List.finRange (count width-1)).map (fun n => (j,n))
theorem everyJob {width} (j : WindowJob width) : j∈allJobs width :=
  List.mem_flatMap.mpr ⟨j.1,List.mem_finRange _,List.mem_map.mpr ⟨j.2,List.mem_finRange _,rfl⟩⟩

inductive WindowBus | left | right | square | result deriving DecidableEq, Repr

def WindowBus.width (cache : Bool) : WindowBus → Nat
  | .square => if cache then 255 else 0
  | _ => 510

private def parentPin {width} (j : WindowJob width) : WindowBus → Nat
  | .left => (windowAt width (window j).val).output
  | .right => priorPin width (window j).val
  | .square => (windowAt width (window j).val).output+510
  | .result => sumPin width (window j).val

private def childPin {C width} (ch : Children C) (j : WindowJob width) : WindowBus → Nat
  | .left => 1 | .right => 511 | .square => 1021 | .result => (ch (cached j)).resultPin

def srcDst {C params width ix} (b : ScalarBatch C params width ix) (ch : Children C)
    (inv : WindowJob width → Nat) (j : WindowJob width) (part : WindowBus) (k : Nat) :=
  let u := b.use j.1
  let p := u.frame.member.group.pinRef u.inv (parentPin j part+k)
  let c := (ch (cached j)).member.group.pinRef (inv j) (childPin ch j part+k)
  if part=.result then (p,c) else (c,p)

private abbrev lanes {C params width ix} (b : ScalarBatch C params width ix) (ch : Children C)
    (inv : WindowJob width → Nat) (ports : PortIndex) (j : WindowJob width) (part : WindowBus) :=
  ∀ k : Fin (part.width (cached j)), let (dst,src) := srcDst b ch inv j part k.val
    bound C ports dst [src]=true

private abbrev fits {C params width ix} (b : ScalarBatch C params width ix) (ch : Children C)
    (j : WindowJob width) (part : WindowBus) :=
  parentPin j part+part.width (cached j)≤64*(b.use j.1).frame.member.group.body.usedWords+1 ∧
  childPin ch j part+part.width (cached j)≤64*(ch (cached j)).member.group.body.usedWords+1

private def CheckedFor (p : WindowBus → Prop) := p .left ∧ p .right ∧ p .square ∧ p .result
private instance {p : WindowBus → Prop} [Decidable (p .left)] [Decidable (p .right)]
    [Decidable (p .square)] [Decidable (p .result)] : Decidable (CheckedFor p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
private theorem CheckedFor.all {p : WindowBus → Prop} (h : CheckedFor p) (bus : WindowBus) : p bus := by
  cases bus
  exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]

structure WindowPlacement {C params width ix} (b : ScalarBatch C params width ix) (ch : Children C) (ports : PortIndex) where
  inv : WindowJob width → Nat
  active : ∀ j, inv j<(ch (cached j)).member.group.invocations
  bounds : ∀ cache, (ch cache).member.group.body.checkPinBounds
  unique : Function.Injective (fun j => ((ch (cached j)).member.group.wordBase,inv j))
  separate : ∀ cache i, (ch cache).member.group.wordBase≠(b.use i).frame.member.group.wordBase ∧
    (ch cache).member.group.wordBase≠(b.use i).parent.group.wordBase
  space : ∀ j, CheckedFor (fits b ch j)
  checks : ∀ j, CheckedFor (lanes b ch inv ports j)

def windowPlacement? {C params width ix} (b : ScalarBatch C params width ix) (ch : Children C)
    (ports : PortIndex) (uses : Array ChildUse) : Option (WindowPlacement b ch ports) := do
  let ids ← Vector.ofFnM (n:=9) fun i => Vector.ofFnM (n:=count width-1) fun n => do
    let job : WindowJob width := (i,n)
    let u := b.use i
    let hit ← uses.find? (fun use => use.parent.wordBase==u.frame.member.group.wordBase && use.parentIndex==u.inv &&
      use.site.retPin==sumPin width (window job).val && use.child.wordBase==(ch (cached job)).member.group.wordBase)
    return hit.childIndex
  let inv (j : WindowJob width) := ids[j.1][j.2]
  let unique ← uniqueAddresses? (allJobs width) everyJob (fun j => ((ch (cached j)).member.group.wordBase,inv j))
  if ok : (∀ j, inv j<(ch (cached j)).member.group.invocations) ∧ (∀ cache, (ch cache).member.group.body.checkPinBounds=true) ∧
      (∀ cache i, (ch cache).member.group.wordBase≠(b.use i).frame.member.group.wordBase ∧
        (ch cache).member.group.wordBase≠(b.use i).parent.group.wordBase) ∧
      (∀ j, CheckedFor (fits b ch j)) ∧ (∀ j, CheckedFor (lanes b ch inv ports j)) then
    return ⟨inv,ok.1,ok.2.1,unique.down,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
  else none

private def agrees {C width} (ch : Children C) (j : WindowJob width) (parent child : Nat → Bool) :=
  ∀ part (k : Fin (part.width (cached j))), child (childPin ch j part+k.val)=parent (parentPin j part+k.val)

private theorem realize {C params width ix} (b : ScalarBatch C params width ix) (ch : Children C)
    (hw : width=4 ∨ width=8) (j : WindowJob width) {raw seed} (parent : FixedFrame (b.use j.1).frame seed raw) :
    ∃ child, child 0=true ∧ (ch (cached j)).member.group.body.LocalHolds child ∧ agrees ch j raw child ∧
      ∀ i, ((ch (cached j)).factors i).Ready (isSquare i) child := by
  let n := window j
  let base := (b.use j.1).base
  let p := entry width n.val base raw
  let q := prefixPoint width n.val base raw
  have pos : 0<n.val := Nat.zero_lt_succ _
  obtain ⟨v,one,holds,left,right,square,out,products⟩ := (ch (cached j)).make p q (forget_onCurve _) (forget_onCurve _)
    (fun h => chordLegal hw n.isLt (of_decide_eq_false h) base raw)
  have first := parent.lookups n
  have second := parent.prior hw n pos
  have sum := parent.accumulators n pos
  refine ⟨v,one,holds,?_,products⟩
  intro part k
  cases part with
  | left => exact (left k).trans (first.1 k).symm
  | right => exact (right k).trans (second k).symm
  | result =>
    have eqn : p.add q=prefixPoint width (n.val+1) base raw := entry_add hw n.isLt base raw
    exact (out k).trans ((congrArg (fun t => PointFrame.coordBit (coordinates t) k) eqn).trans (sum k).symm)
  | square =>
    by_cases h : cached j=true
    · have small : k.val<255 := by simpa only [WindowBus.width,h,ite_true] using k.isLt
      exact (square h ⟨k.val,small⟩).trans (first.2 (of_decide_eq_true h) ⟨k.val,small⟩).symm
    · simpa [WindowBus.width,h] using k.isLt

def WindowPlacement.Holds {C params width ix b ch ports} (a : @WindowPlacement C params width ix b ch ports)
    (W : Witness C.numWords) : Prop :=
  ∀ j, let g := (ch (cached j)).member.group
    g.body.LocalHolds (g.pinVal W (a.inv j)) ∧
    (∀ part (k : Fin (part.width (cached j))), let (dst,src) := srcDst b ch a.inv j part k.val
      Path.ZeroLane W (ports (equation dst [src]))) ∧
    agrees ch j ((b.use j.1).frame.member.group.pinVal W (b.use j.1).inv) (g.pinVal W (a.inv j)) ∧
    ∃ raw, (∀ i, ((ch (cached j)).factors i).Ready (isSquare i) raw) ∧
      TransferPrf.Same g.body (g.pinVal W (a.inv j)) raw

private theorem placedLanes {C params width ix b ch ports} (a : @WindowPlacement C params width ix b ch ports)
    (W : Witness C.numWords) (j : WindowJob width)
    (agree : agrees ch j ((b.use j.1).frame.member.group.pinVal W (b.use j.1).inv)
      ((ch (cached j)).member.group.pinVal W (a.inv j))) :
    ∀ part (k : Fin (part.width (cached j))), let (dst,src) := srcDst b ch a.inv j part k.val
      Path.ZeroLane W (ports (equation dst [src])) := by
  intro part k
  apply NoteParent.copied ((a.checks j).all part k)
  have pins := agree part k
  cases part <;> simp only [eval,Bool.xor_false] <;> first | exact pins | exact pins.symm

theorem WindowPlacement.transport {C params width ix b ch ports} (a : @WindowPlacement C params width ix b ch ports)
    {old W : Witness C.numWords} (before : a.Holds old)
    (parent : ∀ i, let u := b.use i
      TransferPrf.Same u.frame.member.group.body (u.frame.member.group.pinVal W u.inv) (u.frame.member.group.pinVal old u.inv))
    (child : ∀ j, let g := (ch (cached j)).member.group
      TransferPrf.Same g.body (g.pinVal W (a.inv j)) (g.pinVal old (a.inv j))) : a.Holds W := by
  intro j
  obtain ⟨gates,_,values,raw,factors,physical⟩ := before j
  have same : agrees ch j ((b.use j.1).frame.member.group.pinVal W (b.use j.1).inv)
      ((ch (cached j)).member.group.pinVal W (a.inv j)) := by
    intro part k
    have range := (a.space j).all part
    exact (child j _ (by have := k.isLt;have := range.2;omega)).trans
      ((values part k).trans (parent j.1 _ (by have := k.isLt;have := range.1;omega)).symm)
  refine ⟨?_,placedLanes a W j same,same,raw,factors,fun k hk => (child j k hk).trans (physical k hk)⟩
  intro e
  have kept := localEq (a.bounds _) (child j)
  rw [kept .a e,kept .b e,kept .c e]
  exact gates e

theorem WindowPlacement.install {C params width ix b ch ports} (a : @WindowPlacement C params width ix b ch ports)
    (hw : width=4 ∨ width=8) {pub : Witness C.publicWords} (old : Witness C.numWords)
    (publicOld : C.toInstance.PublicHolds pub old) (words : checkWords C.numWords C.publicWords C.groups.toList)
    (prior : ∀ i, (b.use i).Placed old) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ (∀ i, (b.use i).Placed W) ∧ a.Holds W ∧
      ∀ g∈C.groups.toList, ∀ i<g.invocations, (∀ j, ((ch (cached j)).member.group.wordBase,a.inv j)≠(g.wordBase,i)) →
        ∀ k≤64*g.body.usedWords, g.pinVal W i k=g.pinVal old i k := by
  let raw i := (prior i).values.choose
  let localChild (j : WindowJob width) := realize b ch hw j (raw:=raw j.1) (prior j.1).values.choose_spec.1
  obtain ⟨W,pub,read,keep⟩ := installBatch old publicOld words (allJobs width) everyJob (fun j => (ch (cached j)).member.group)
    a.inv (fun j => (localChild j).choose) (fun j => (ch (cached j)).member.member) a.active a.unique
    (fun j => (localChild j).choose_spec.1)
  have unchanged g (hm : g∈C.groups.toList) i (hi : i<g.invocations) (miss : ∀ cache, (ch cache).member.group.wordBase≠g.wordBase) :=
    keep g hm i hi (fun j eqn => miss (cached j) (congrArg Prod.fst eqn))
  have parent i := unchanged _ (b.use i).frame.member.member _ (b.use i).active (fun cache => (a.separate cache i).1)
  have fixed i := (prior i).transport (unchanged _ (b.use i).parent.member _ (b.use i).parentActive
    (fun cache => (a.separate cache i).2)) (parent i)
  refine ⟨W,pub,fixed,?_,keep⟩
  intro j
  have values : agrees ch j ((b.use j.1).frame.member.group.pinVal W (b.use j.1).inv)
      ((ch (cached j)).member.group.pinVal W (a.inv j)) := by
    intro part k
    have range := (a.space j).all part
    have hp : parentPin j part+k.val≤64*(b.use j.1).frame.member.group.body.usedWords := by have := range.1;have := k.isLt;omega
    have hc : childPin ch j part+k.val≤64*(ch (cached j)).member.group.body.usedWords := by have := range.2;have := k.isLt;omega
    exact (read j _ hc).trans (((localChild j).choose_spec.2.2.1 part k).trans
      (((parent j.1 _ hp).trans ((prior j.1).values.choose_spec.2 _ hp)).symm))
  refine ⟨?_,placedLanes a W j values,values,(localChild j).choose,(localChild j).choose_spec.2.2.2,read j⟩
  intro e
  have same := localEq (a.bounds _) (read j)
  rw [same .a e,same .b e,same .c e]
  exact (localChild j).choose_spec.2.1 e

/-- Combine the transfer, its nine fixed-base invocations and every
window-addition child, while retaining the original opening's physical copies. -/
def WindowPlacement.onOpening? {C params width ix b ch ports} (a : @WindowPlacement C params width ix b ch ports)
    (hw : width=4 ∨ width=8) (m : TransferInputs.Members C) {hash roots constants} {path : Path.CertifiedPaths C m.groups hash roots constants}
    {prf} {note : GroupMember C} {nd kd cm l idx slots copies}
    (motion : TransferInputs.OpeningMotion path prf note.group nd kd cm l idx slots copies)
    (prior : ∀ {s t}, RecoveryJoinSplit.transferRules RecoveryJoinSplit.Orchard.parameters s t →
      ∃ old, TransferInputs.OpeningWitness path prf note.group nd kd cm l idx slots copies s t old ∧ ∀ i, (b.use i).Placed old) :
    Option (PLift (∀ {s t}, RecoveryJoinSplit.transferRules RecoveryJoinSplit.Orchard.parameters s t →
      ∃ W, TransferInputs.OpeningWitness path prf note.group nd kd cm l idx slots copies s t W ∧
        (∀ i, (b.use i).Placed W) ∧ a.Holds W)) := do
  if ok : checkWords C.numWords C.publicWords C.groups.toList ∧
      (∀ cache, ∀ g∈TransferInputs.openingGroups path prf note.group, (ch cache).member.group.wordBase≠g.wordBase) then
    return ⟨by
      intro s t valid
      obtain ⟨old,opening,fixed⟩ := prior valid
      obtain ⟨W,pub,parents,children,keep⟩ := a.install hw old opening.1.rest.publicBytes ok.1 fixed
      have now := motion valid opening pub (fun g hg i hi => keep g (TransferInputs.openingMember m path prf note hg)
        i hi (fun j e => ok.2 (cached j) g hg (congrArg Prod.fst e)))
      exact ⟨W,now,parents,children⟩⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
