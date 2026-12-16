import Proofs.Transaction.Notes.CallOperands
import Proofs.Transaction.Root.ParentsExport

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit NoteInput PoseidonProof TransferPrf PositionalPorts RecoveryBlake2

def callInput (g : RootGroups) (note : ChipGroup) (j : Fin 2) (old : Bool) (k : Nat) : BitRef × Refs :=
  let p := if old then NoteInput.input else NoteInput.output
  let caller := if old then g.input else g.output
  (note.pinRef (invocation j old).val (1+k),[caller.pinRef j.val (p.pin k)])

def callOutput (g : RootGroups) (note : ChipGroup) (nd : ChipDef) (j : Fin 2) (old : Bool) (k : Nat) : BitRef × Refs :=
  let caller := if old then g.input else g.output
  let pin := if old then g.pins.inputCmx else g.pins.outputCmx
  (caller.pinRef j.val (pin+k),(nd.output[k]?.getD #[]).toList.map (note.pinRef (invocation j old).val))

def copyChecks (C : ChipCircuit) (g : RootGroups) (note : ChipGroup) (nd : ChipDef) (idx : PortIndex) :=
  (List.finRange 2).all (fun j => [true,false].all (fun old =>
    (List.finRange 1087).all (fun k => let (d,s) := callInput g note j old k.val;bound C idx d s) &&
    (List.finRange 765).all (fun k => let (d,s) := callOutput g note nd j old k.val;bound C idx d s)))

structure NoteCallCopies {C : ChipCircuit} (g : RootGroups) (note : ChipGroup) (nd : ChipDef)
    (idx : PortIndex) (W : Witness C.numWords) : Prop where
  args : ∀ (j : Fin 2) (old : Bool) (k : Fin 1087), let (d,s) := callInput g note j old k.val
    Path.ZeroLane W (idx (equation d s))
  returns : ∀ (j : Fin 2) (old : Bool) (k : Fin 765), let (d,s) := callOutput g note nd j old k.val
    Path.ZeroLane W (idx (equation d s))

attribute [local irreducible] openNote keys Orchard.parameters NoteInput.recipient

theorem callCopies {C : ChipCircuit} {g : RootGroups} {hash ports constants} {path : Path.CertifiedPaths C g hash ports constants}
    {prf note nd kd cm l ix s t W} (frames : KeyParent.Combined path prf note g.keys nd kd cm l ix s t W)
    (raw : Placed g s t W) (h : transferRules Orchard.parameters s t) (idx : PortIndex)
    (ok : copyChecks C g note nd idx) : NoteCallCopies g note nd idx W := by
  have ck (j : Fin 2) (b : Bool) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp ok j (List.mem_finRange _)) b (by cases b <;> decide))
  constructor
  · intro j b k
    have check := List.all_eq_true.mp (ck j b).1 k (List.mem_finRange _)
    apply NoteParent.copied check
    have child := childArg (frames.notes.args (invocation j b)) k
    cases b with
    | true =>
      have parent := (inputArgs (g:=g) (raw.inputs j) h).atBit k
      simpa only [callInput,ite_true,eval,Bool.xor_false,ChipGroup.pinVal] using child.trans parent.symm
    | false =>
      have parent := (outputArgs (g:=g) (raw.outputs j) h).atBit k
      simpa only [callInput,ite_false,Bool.false_eq_true,eval,Bool.xor_false,ChipGroup.pinVal] using child.trans parent.symm
  · intro j b k
    have check := List.all_eq_true.mp (ck j b).2 k (List.mem_finRange _)
    apply NoteParent.copied check
    have child := frames.notes.result (invocation j b) k
    dsimp only at child
    have out : let v := noteOperands s t (invocation j b)
        PackedAdder.parity (note.pinVal W (invocation j b).val) (nd.output[k.val]?.getD #[]).toList=
          noteReturn (openNote Orchard.parameters v.1 v.2.1 v.2.2) k.val := by
      dsimp only
      by_cases low : k.val<510
      · rw [noteReturn,ite_eq_left low]
        simpa only [dite_eq_left low,show Fin.ofNat 510 k.val=⟨k.val,low⟩ from Fin.ext (Nat.mod_eq_of_lt low)] using child
      · simpa only [noteReturn,ite_eq_right low,dite_eq_right low] using child
    cases b with
    | true =>
      have parent := raw.inputs j 8 k.val k.isLt
      change _=noteReturn _ k.val at parent
      have args : noteOperands s t (invocation j true)=((t.inputs j).toOpening,
          recipient (keys Orchard.parameters t.spendingKey) (t.inputs j).toInputNote,(t.inputs j).rho) := by fin_cases j <;> rfl
      simp only [args] at out
      simp only [ite_true,evalForm]
      exact parent.trans out.symm
    | false =>
      have parent := raw.outputs j 5 k.val k.isLt
      change _=noteReturn _ k.val at parent
      have args : noteOperands s t (invocation j false)=((t.outputs j).toOpening,(t.outputs j).pk,s.nullifier j) := by fin_cases j <;> rfl
      simp only [args] at out
      simp only [Bool.false_eq_true,ite_false,evalForm]
      exact parent.trans out.symm

/-- All 7,408 argument and result copies of the four note calls hold on the
same packed transfer assignment as the complete input and output frames. -/
theorem withNoteCalls {C : ChipCircuit} {g : RootGroups} {hash ports constants} {path : Path.CertifiedPaths C g hash ports constants}
    {prf note nd kd cm l ix slots}
    (prior : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords,
      KeyParent.Combined path prf note g.keys nd kd cm l ix s t W ∧ Placed g s t W ∧
      Parents g t W ∧ TransferProof.decode g s.encode W=some (s,t) ∧ RootCopies g slots W)
    (idx : PortIndex) (ok : copyChecks C g note nd idx) {s t} (h : transferRules Orchard.parameters s t) :
    ∃ W : Witness C.numWords, KeyParent.Combined path prf note g.keys nd kd cm l ix s t W ∧ Placed g s t W ∧
      Parents g t W ∧ TransferProof.decode g s.encode W=some (s,t) ∧ RootCopies g slots W ∧ NoteCallCopies g note nd idx W := by
  obtain ⟨W,frames,raw,parents,decoded,root⟩ := prior h
  exact ⟨W,frames,raw,parents,decoded,root,callCopies frames raw h idx ok⟩

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
