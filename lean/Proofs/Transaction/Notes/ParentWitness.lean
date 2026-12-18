import Proofs.Compiler.Wiring.BusWriter
import Proofs.Transaction.Notes.BlindValues
import Proofs.Transaction.Notes.Export

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteParent
open RecoveryJoinSplit HashBased TransferPrf PackedAdder

/-- The independently derived fields and both PRF intermediates at their
actual parent addresses, including the returned blinder and cached square. -/
def region (cm : Nat) (i : Fin 11) : BusWriter.Region :=
  match i.val with
  | 0 => ⟨1,576⟩
  | 1 => ⟨577,255⟩
  | 2 => ⟨832,256⟩
  | 3 => ⟨1089,512⟩
  | 4 => ⟨1601,255⟩
  | 5 => ⟨1857,512⟩
  | 6 => ⟨2369,255⟩
  | 7 => ⟨cm,510⟩
  | 8 => ⟨cm-765,510⟩
  | 9 => ⟨cm-255,255⟩
  | _ => ⟨2624,510⟩

def data (s : Statement) (t : Transfer) (j : Fin 4) (i : Fin 11) (k : Nat) : Bool :=
  let ⟨o,pk,rho⟩ := noteOperands s t j
  match i.val with
  | 0 => Path.byteBitAt (NoteInput.fields o.gd pk o.value) k
  | 1 => rho.val.testBit k
  | 2 => Path.byteBitAt o.seed k
  | 3 => (digest (material s t (.psi j))).testBit k
  | 4 => (reduced (material s t (.psi j)) (.psi j)).testBit k
  | 5 => (digest (material s t (.randomness j))).testBit k
  | 6 => (reduced (material s t (.randomness j)) (.randomness j)).testBit k
  | 7 => PointFrame.coordBit (PointAddition.coordinates (openNote Orchard.parameters o pk rho).1) (Fin.ofNat 510 k)
  | 8 => TransferInputs.TransferAddition.pointBit (TransferInputs.TransferAddition.notePair s t j).2 k
  | 9 => TransferInputs.TransferAddition.squareBit (TransferInputs.TransferAddition.notePair s t j).1 k
  | _ => TransferInputs.TransferAddition.pointBit (TransferInputs.TransferAddition.notePair s t j).1 k

def returnBus (cm : Nat) := Array.ofFn fun k : Fin 765 =>
  if k.val<510 then #[cm+k.val] else #[1601+(k.val-510)]

structure Checked (d : ChipDef) (cm : Nat) : Prop where
  bounds : BusWriter.valid (region cm) (64*d.body.usedWords)
  empty : (List.range (64*d.body.packets)).all (fun j => gateAt d.body j [] [] [])
  abi : d.output=returnBus cm

def check? (d : ChipDef) (cm : Nat) : Option (PLift (Checked d cm)) :=
  if h : BusWriter.valid (region cm) (64*d.body.usedWords)=true ∧
      (List.range (64*d.body.packets)).all (fun j => gateAt d.body j [] [] [])=true ∧ d.output=returnBus cm
  then some ⟨⟨h.1,h.2.1,h.2.2⟩⟩ else none

def Values (cm : Nat) (s : Statement) (t : Transfer) (j : Fin 4) (w : Nat → Bool) : Prop :=
  ∀ (i : Fin 11) (k : Nat), k<(region cm i).width → w ((region cm i).start+k)=data s t j i k

theorem complete {d cm} (ck : Checked d cm) (s : Statement) (t : Transfer) (j : Fin 4) (other : Nat → Bool)
    (one : other 0=true) : ∃ z, z 0=true ∧ d.body.LocalHolds z ∧ Values cm s t j z := by
  let z := BusWriter.write (region cm) (data s t j) other
  refine ⟨z,(BusWriter.unit ck.bounds ..).trans one,fun e => ?_,fun i k hk => BusWriter.atBit ck.bounds (data s t j) other i k hk⟩
  exact (gateAt_iff (List.all_eq_true.mp ck.empty e.val (List.mem_range.mpr e.isLt)) z).mpr rfl

attribute [local irreducible] openNote noteOperands expandSeed keys Orchard.parameters

private theorem psiIsNote (s : Statement) (t : Transfer) (j : Fin 4) :
    reduced (material s t (.psi j)) (.psi j) =
      (openNote Orchard.parameters (noteOperands s t j).1 (noteOperands s t j).2.1 (noteOperands s t j).2.2).2.val := by
  simp only [reduced,material,Use.modulus,Use.isBase,openNote,↓reduceIte]
  generalize noteOperands s t j = tuple
  rcases tuple with ⟨o,pk,rho⟩
  rfl

/-- All 765 output bits of the note parent for its specified transfer. -/
theorem Values.returned {d cm} (ck : Checked d cm) {s t j w} (v : Values cm s t j w) (k : Fin 765) :
    let p := noteOperands s t j
    let result := openNote Orchard.parameters p.1 p.2.1 p.2.2
    parity w (d.output[k.val]?.getD #[]).toList =
      if low : k.val<510 then PointFrame.coordBit (PointAddition.coordinates result.1) ⟨k.val,low⟩
      else result.2.val.testBit (k.val-510) := by
  dsimp only
  rw [ck.abi,returnBus,Array.getElem?_ofFn,dite_eq_left k.isLt]
  by_cases low : k.val<510
  · simp only [ite_eq_left low,dite_eq_left low,Option.getD_some,List.toList_toArray,parity,Bool.xor_false]
    have b := v 7 k.val (by exact low)
    change w (cm+k.val)=_ at b
    rw [b]
    change PointFrame.coordBit _ (Fin.ofNat 510 k.val)=PointFrame.coordBit _ ⟨k.val,low⟩
    exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt low))
  · simp only [ite_eq_right low,dite_eq_right low,Option.getD_some,List.toList_toArray,parity,Bool.xor_false]
    have b := v 4 (k.val-510) (by change k.val-510<255;omega)
    change w (1601+(k.val-510))=_ at b
    rw [b]
    change (reduced (material s t (.psi j)) (.psi j)).testBit _=_
    rw [psiIsNote]

end Ironwood.R1CS.Circuit.JoinSplit.NoteParent
