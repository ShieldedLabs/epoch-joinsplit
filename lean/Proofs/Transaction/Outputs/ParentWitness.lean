import Proofs.Transaction.Notes.PrivatePointData

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit PoseidonProof Reduction PackedAdder

structure OutputWriter (b : ChipBody) (p : ReturnPins) where
  gd : PrivatePoint.Writer NoteInput.outputGd b
  pk : PrivatePoint.Writer NoteInput.outputPk b
  gdClear : clear (outputRegion p) 769 3323
  pkClear : clear (outputRegion p) 3841 6395
  padding : (List.range (64*b.packets-4097)).all fun k => gateAt b (4097+k) [] [] []

def outputWriter? (b : ChipBody) (p : ReturnPins) : Option (OutputWriter b p) := do
  let gd ← PrivatePoint.writer? NoteInput.outputGd b
  let pk ← PrivatePoint.writer? NoteInput.outputPk b
  if ok : clear (outputRegion p) 769 3323 ∧ clear (outputRegion p) 3841 6395 ∧
      (List.range (64*b.packets-4097)).all (fun k => gateAt b (4097+k) [] [] []) then
    return ⟨gd,pk,ok.1,ok.2.1,ok.2.2⟩
  else none

/-- All gates and the field-coordinate buses of the two private point
checks in one output frame. The all-zero output recipient remains admissible. -/
theorem completeOutput {g : RootGroups} (wr : OutputWriter g.output.body g.pins) {s t j}
    (h : transferRules Orchard.parameters s t) (w : Nat → Bool) (unit : w 0=true)
    (raw : OutputValues g.pins s t j w) :
    ∃ u, u 0=true ∧ g.output.body.LocalHolds u ∧ OutputValues g.pins s t j u ∧
      PrivatePoint.Products NoteInput.outputGd (t.outputs j).gd u ∧ PrivatePoint.Products NoteInput.outputPk (t.outputs j).pk u := by
  obtain ⟨a,keep,first⟩ := PrivatePoint.splice wr.gd w unit (outputGd (g:=g) raw (h.2.2 j).2.1)
    (by intro z eqn k hk;exact (Nat.not_lt_zero _ hk).elim)
  have unitA : a 0=true := (keep _ (Or.inl (by decide))).trans unit
  have args : OutputValues g.pins s t j a := fun i k hk =>
    (keep _ (clearPin wr.gdClear i hk)).trans (raw i k hk)
  obtain ⟨u,restore,second⟩ := PrivatePoint.splice wr.pk a unitA (outputPk (g:=g) args (h.2.2 j).2.2.1)
    (fun z ext => (first z (agree_lower ext (by decide))).1)
  have secondNow := second u (fun _ _ => rfl)
  have gdNow := first u (fun k hk => (restore k (Or.inl (by change k<3841;change k<3323 at hk;omega))).symm)
  refine ⟨u,(restore _ (Or.inl (by decide))).trans unitA,?_,fun i k hk => (restore _ (clearPin wr.pkClear i hk)).trans
    (args i k hk),gdNow.2,secondNow.2⟩
  intro e
  by_cases lt : e.val<4097
  · exact secondNow.1 e.val lt
  · have pad := List.all_eq_true.mp wr.padding (e.val-4097) (List.mem_range.mpr (by have := e.isLt;omega))
    rw [show 4097+(e.val-4097)=e.val by omega] at pad
    exact (gateAt_iff pad u).mpr rfl

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
