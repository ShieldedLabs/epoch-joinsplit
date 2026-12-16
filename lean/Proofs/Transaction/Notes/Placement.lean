import Proofs.Transaction.Notes.PrfCopies

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteParent
open RecoveryJoinSplit TransferPrf PoseidonProof CompiledWitness

structure Placed {C : ChipCircuit} (g : ChipGroup) (d : ChipDef) (cm : Nat) (s : Statement) (t : Transfer)
    (W : Witness C.numWords) : Prop where
  holds : ∀ j : Fin 4, g.body.LocalHolds (g.pinVal W j.val)
  args : ∀ j : Fin 4, Values cm s t j (g.pinVal W j.val)
  result : ∀ (j : Fin 4) (k : Fin 765),
    let a := noteOperands s t j
    let res := openNote Orchard.parameters a.1 a.2.1 a.2.2
    PackedAdder.parity (g.pinVal W j.val) (d.output[k.val]?.getD #[]).toList =
      if h : k.val<510 then PointFrame.coordBit (PointAddition.coordinates res.1) ⟨k.val,h⟩ else res.2.val.testBit (k.val-510)

theorem install {C : ChipCircuit} (g : GroupMember C) (template : ChipDef) (cm : Nat)
    (ck : Checked {template with body:=g.group.body} cm) (count : 4≤g.group.invocations)
    (size : C.publicWords=26) (words : checkWords C.numWords C.publicWords C.groups.toList)
    (s : Statement) (t : Transfer) (old : Witness C.numWords)
    (prefixOK : C.toInstance.PublicHolds (Public.packFor size s.encode) old) :
    ∃ W : Witness C.numWords, C.toInstance.PublicHolds (Public.packFor size s.encode) W ∧
      Placed g.group template cm s t W ∧ ∀ h∈C.groups.toList, h.wordBase≠g.group.wordBase → Preserved old W h := by
  classical
  let d := {template with body:=g.group.body}
  let build (j : Fin 4) := complete ck s t j (g.group.pinVal old j.val) prefixOK.2.2.1
  let f (j : Fin 4) : Nat → Bool := (build j).choose
  let v : CompiledWitness.Values := fun h i =>
    if h.wordBase=g.group.wordBase ∧ i<4 then f (Fin.ofNat 4 i) else h.pinVal old i
  let W := assemble C (Public.packFor size s.encode) v
  have pos : 0<C.publicWords := by omega
  have unit := TransferProof.statementUnit size s
  have addr (j : Fin 4) : v g.group j.val=f j := by
    simp only [v,ite_eq_left (show g.group.wordBase=g.group.wordBase ∧ j.val<4 from ⟨rfl,j.isLt⟩),Fin.ofNat_val_eq_self]
  have pinRead (j : Fin 4) : Same g.group.body (g.group.pinVal W j.val) (f j) := by
    intro p hp
    exact (pin (v:=v) words unit pos g.member (j.isLt.trans_le count) hp ((addr j) ▸ (build j).choose_spec.1)).trans (congrFun (addr j) _)
  have fields (j : Fin 4) : Values cm s t j (g.group.pinVal W j.val) := by
    intro i k h
    exact (pinRead j _ (BusWriter.address ck.bounds i h)).trans ((build j).choose_spec.2.2 i k h)
  refine ⟨W,publicHolds _ _ pos (cursorBound words) unit,⟨?_,fields,fun j k => (fields j).returned ck k⟩,?_⟩
  · intro j e
    exact (PackedAdder.gateAt_iff (List.all_eq_true.mp ck.empty e.val (List.mem_range.mpr e.isLt)) _).mpr rfl
  · intro h hm different i hi p hp
    have keep : v h i=h.pinVal old i := by simp [v,different]
    exact (pin (v:=v) words unit pos hm hi hp (keep ▸ prefixOK.2.2.1)).trans (congrFun keep _)

def preserves {C} (note : ChipGroup) (prf : Groups C) (root : RootGroups) (hash : ChipGroup) :=
  unrelated prf note ∧ root.path.wordBase≠note.wordBase ∧ hash.wordBase≠note.wordBase ∧ root.balance.wordBase≠note.wordBase

instance {C} (note : ChipGroup) (prf : Groups C) (root : RootGroups) (hash : ChipGroup) :
    Decidable (preserves note prf root hash) := by unfold preserves;infer_instance

/-- Certified application of all four note-parent constructors to the same
packed witness as both paths, signed balance and all personalized expansions. -/
def certify {C : ChipCircuit} (root : TransferProof.Members C) {hash pathPorts constants}
    (path : Path.CertifiedPaths C root.groups hash pathPorts constants) (prf : Groups C)
    (joint : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords, Joint prf path s t W)
    (g : GroupMember C) (d : ChipDef) (cm : Nat) (ix : RecoveryBlake2.PortIndex) :
    Option (PLift (∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords, Joint prf path s t W ∧
      Placed g.group d cm s t W ∧ Digests prf g.group cm ix W)) := do
  let leaf ← check? {d with body:=g.group.body} cm
  let pc ← TransferPrf.checked? prf
  if ok : 4≤g.group.invocations ∧ checkWords C.numWords C.publicWords C.groups.toList=true ∧
      preserves g.group prf root.groups hash ∧ 0<root.groups.balance.invocations ∧
      320≤64*root.groups.balance.body.usedWords ∧ root.groups.balance.body.checkPinBounds=true ∧
      (List.finRange 4).all (fun j => [false,true].all fun b =>
        let (c,r) := sites prf g.group cm j b
        r.check c C ix && Reduction.resultCheck r C ix)=true then
    return ⟨by
      intro s t opening
      obtain ⟨count,words,apart,active,space,bb,checks⟩ := ok
      obtain ⟨sep,p,h,b⟩ := apart
      obtain ⟨old,jointOld⟩ := joint opening
      obtain ⟨W,pub,parents,keep⟩ := install g d cm leaf.down count path.size words s t old jointOld.publicBytes
      have now : Joint prf path s t W := jointOld.transport pub pc.down (keep _ prf.hash.member (Ne.symm sep.1))
        (by intro v;cases v <;> first | exact keep _ prf.base.member (Ne.symm sep.2.1) | exact keep _ prf.scalar.member (Ne.symm sep.2.2))
        (keep _ path.placement.pathMember (by rw [path.pathGroup];exact p))
        (keep _ path.placement.hashMember (by rw [path.hashGroup];exact h)) (keep _ root.balance b) active space bb
      refine ⟨W,now,parents,digests now.expansions pc.down.hashOK parents.args ix ?_⟩
      intro j long
      exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checks j (List.mem_finRange _)) long (by cases long <;> decide))⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.NoteParent
