import Proofs.Transaction.Keys.Placement

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyParent
open RecoveryJoinSplit PoseidonProof TransferPrf

structure Combined {C : ChipCircuit} {root : RootGroups} {hash ports constants} (path : Path.CertifiedPaths C root hash ports constants)
    (prf : Groups C) (note key : ChipGroup) (nd kd : ChipDef) (cm : Nat) (l : Layout) (ix : RecoveryBlake2.PortIndex)
    (s : Statement) (t : Transfer) (W : Witness C.numWords) : Prop where
  rest : Joint prf path s t W
  notes : NoteParent.Placed note nd cm s t W
  keyFrame : Placed key l kd s t W
  noteReturns : NoteParent.Digests prf note cm ix W
  noteInputs : NoteParent.AllInputs prf note cm ix W
  keyPorts : Copies prf key ix W

/-- Specialize the key and four note constructors at their actual group,
pin, invocation and copy-lane addresses. All twelve expansions and both
authentication paths remain in the same compiled witness. -/
def certify {C : ChipCircuit} (root : TransferProof.Members C) {hash ports constants}
    (path : Path.CertifiedPaths C root.groups hash ports constants) (prf : Groups C)
    (note key : GroupMember C) (nd kd : ChipDef) (cm : Nat) (l : Layout) (ix : RecoveryBlake2.PortIndex)
    (prior : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords, Joint prf path s t W ∧
      NoteParent.Placed note.group nd cm s t W ∧ NoteParent.Digests prf note.group cm ix W) :
    Option (PLift (∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords,
      Combined path prf note.group key.group nd kd cm l ix s t W)) := do
  let nc ← NoteParent.check? {nd with body:=note.group.body} cm
  let kc ← check? {kd with body:=key.group.body} l
  let pc ← TransferPrf.checked? prf
  if h : CompiledWitness.checkWords C.numWords C.publicWords C.groups.toList=true ∧
      0<key.group.invocations ∧ key.group.body.checkPinBounds=true ∧
      4≤note.group.invocations ∧ note.group.wordBase≠key.group.wordBase ∧
      NoteParent.preserves key.group prf root.groups hash ∧ 0<root.groups.balance.invocations ∧
      320≤64*root.groups.balance.body.usedWords ∧ root.groups.balance.body.checkPinBounds=true ∧
      (List.finRange 4).all (fun j =>
        ([false,true].all fun b => let (c,r) := NoteParent.sites prf note.group cm j b
          c.checkCalls C ix && r.check c C ix && Reduction.resultCheck r C ix) &&
        (let (c,r) := sites prf key.group j
         c.checkCalls C ix && r.check c C ix && Reduction.resultCheck r C ix))=true then
    return ⟨by
      intro s t opening
      obtain ⟨words,ka,kb,count,diff,apart,ba,bs,bb,checks⟩ := h
      obtain ⟨sep,pg,hg,bg⟩ := apart
      obtain ⟨old,jointOld,noteOld,_⟩ := prior opening
      obtain ⟨W,pub,keyNow,keep⟩ := install key l kd kc ka kb path.size words opening old jointOld.publicBytes
      have now := jointOld.transport pub pc.down (keep _ prf.hash.member (Ne.symm sep.1))
        (by intro b;cases b <;> first | exact keep _ prf.base.member (Ne.symm sep.2.1) | exact keep _ prf.scalar.member (Ne.symm sep.2.2))
        (keep _ path.placement.pathMember (by rw [path.pathGroup];exact pg))
        (keep _ path.placement.hashMember (by rw [path.hashGroup];exact hg)) (keep _ root.balance bg) ba bs bb
      have args (j : Fin 4) : NoteParent.Values cm s t j (note.group.pinVal W j.val) :=
        fun i k hk => (keep _ note.member diff _ (j.isLt.trans_le count) _ (BusWriter.address nc.down.bounds i hk)).trans
          (noteOld.args j i k hk)
      have notes : NoteParent.Placed note.group nd cm s t W := ⟨fun _ e =>
        (PackedAdder.gateAt_iff (List.all_eq_true.mp nc.down.empty e.val (List.mem_range.mpr e.isLt)) _).mpr rfl,
        args,fun j k => (args j).returned nc.down k⟩
      have atNote (j : Fin 4) (b : Bool) := List.all_eq_true.mp
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks j (List.mem_finRange j))).1 b (by cases b <;> decide)
      have atKey (j : Fin 4) := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks j (List.mem_finRange j))).2
      refine ⟨W,now,notes,keyNow,NoteParent.digests now.expansions pc.down.hashOK args ix ?_,
        NoteParent.inputCopies now.expansions args pub.2.2.1 ix ?_,copies now.expansions pc.down.hashOK keyNow.fields pub.2.2.1 ix ?_⟩
      · intro j b
        have q := atNote j b
        simp only [Bool.and_eq_true] at q
        exact ⟨q.1.2,q.2⟩
      · intro j b
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (atNote j b)).1).1
      · intro j
        simpa only [Bool.and_eq_true,and_assoc] using atKey j⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.KeyParent
