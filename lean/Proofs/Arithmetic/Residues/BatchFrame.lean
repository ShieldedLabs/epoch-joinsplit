import Proofs.Arithmetic.Residues.HintBatch

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction ResidueFold

structure BatchRegion (b : ChipBody) (e base fresh : Nat) (args : List Span) where
  fields : FieldBatch
  hints : Hints fields base fresh args
  block : Block b (e,fresh) fields.valid (fun _ => True)
  shape : 0<base ∧ base≤fresh
  padding : (List.range (64*b.packets-block.stop.1)).all fun j => gateAt b (block.stop.1+j) [] [] []

def batchRegion (body : ChipBody) (e base fresh : Nat) (args : List Span) (fs : FieldBatch) :
    Option (BatchRegion body e base fresh args) := do
  let hints ← hintWriter fs base fresh args
  let prog ← batchWriter body (e,fresh) fs
  if size : 0<base ∧ base≤fresh then
    if pad : (List.range (64*body.packets-prog.stop.1)).all (fun j => gateAt body (prog.stop.1+j) [] [] []) then
      return ⟨fs,hints,prog,size,pad⟩
    else none
  else none

/-- A single witness extends the original operand values through all shared
residue trees, division hints, arithmetic gates and padding of the batch. -/
theorem BatchRegion.complete {b : ChipBody} {e base fresh : Nat} {args : List Span} (c : BatchRegion b e base fresh args)
    (w : Witness) (one : w 0=true) (valid : canonicalInputs args w) :
    ∃ v, Agree base w v ∧ ∀ z, Agree c.block.stop.2 v z →
      Segment b z e (64*b.packets) ∧ c.fields.valid z := by
  obtain ⟨u,ku,hints⟩ := c.hints.complete w valid
  obtain ⟨v,kv,pass⟩ := c.block.run u ((ku 0 c.shape.1).symm.trans one) hints
  refine ⟨v,agree_trans ku (agree_lower kv c.shape.2),fun z ext => ?_⟩
  have early := agree_trans kv (agree_lower ext c.block.pins)
  refine ⟨fun i lo hi => ?_,hints z early⟩
  by_cases before : i<c.block.stop.1
  · exact (pass z ext).1 i lo before
  · have atGate := List.all_eq_true.mp c.padding (i-c.block.stop.1) (List.mem_range.mpr (by omega))
    rw [show c.block.stop.1+(i-c.block.stop.1)=i by omega] at atGate
    exact (gateAt_iff atGate z).mpr rfl

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
