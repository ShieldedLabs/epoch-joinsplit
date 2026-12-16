import Proofs.Arithmetic.Residues.Witness.Division

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction PastaResidues

def productQ (square : Bool) := if square then 256 else 511

def productRow (square : Bool) : Leaf :=
  ⟨if square then .square ⟨1,255⟩ else .mul ⟨1,255⟩ ⟨256,255⟩,[],
    ⟨productQ square,255⟩,⟨productQ square+255,255⟩⟩

def productValue (square : Bool) (w : Witness) :=
  let x := ResidueSplit.word w 1 255
  let y := if square then x else ResidueSplit.word w 256 255
  x*y

structure ProductFrame (d : ChipDef) (square : Bool) where
  block : Block d.body (0,productQ square+510) (productRow square).validInput (fun _ => True)
  padding : (List.range (64*d.body.packets-block.stop.1)).all fun i => gateAt d.body (block.stop.1+i) [] [] []
  output : d.output=Array.ofFn (fun k : Fin 255 => #[productQ square+255+k.val])

def productWriter (d : ChipDef) (square : Bool) (sched : Schedule) : Option (ProductFrame d square) := do
  let b ← fieldBlocks d.body (productRow square) sched
  if start : (sched.canonicalGate,sched.canonicalPin)=(0,productQ square+510) then
    let block : Block d.body (0,productQ square+510) (productRow square).validInput (fun _ => True) := start ▸ b
    if pad : (List.range (64*d.body.packets-block.stop.1)).all (fun i => gateAt d.body (block.stop.1+i) [] [] []) then
      if out : d.output=Array.ofFn (fun k : Fin 255 => #[productQ square+255+k.val]) then
        return ⟨block,pad,out⟩
      else none
    else none
  else none

private theorem productKeep (sq : Bool) {w z : Witness} (old : Agree (productQ sq) w z) :
    productValue sq z=productValue sq w := by
  cases sq <;> simp only [productValue,Bool.false_eq_true,↓reduceIte,productQ] at old ⊢
  · rw [preserveWord old (by decide : 1+255≤511),preserveWord old (by decide : 256+255≤511)]
  · rw [preserveWord old (by decide : 1+255≤256)]

private theorem productLhs (sq : Bool) (w : Witness) : (productRow sq).lhs w=productValue sq w := by
  cases sq <;> simp [productRow,Leaf.lhs,Product.value,Span.read,linearValue,productValue]

/-- Honest field multiplication or squaring for a complete exported frame:
canonical input values determine the quotient, canonical remainder, all
physical gates including padding, and every bit of the declared return bus. -/
theorem ProductFrame.complete {d : ChipDef} {sq : Bool} (c : ProductFrame d sq) (w : Witness) (one : w 0=true)
    (left : ResidueSplit.word w 1 255<pallas)
    (right : (if sq then ResidueSplit.word w 1 255 else ResidueSplit.word w 256 255)<pallas) :
    ∃ v, Agree (productQ sq) w v ∧ ∀ z, Agree c.block.stop.2 v z →
      d.body.LocalHolds z ∧ ResidueSplit.word z (productQ sq) 255=productValue sq w/pallas ∧
      decode z (fun i => (d.output[i]?.getD #[]).toList) 255=BitVec.ofNat 255 (productValue sq w%pallas) := by
  let pin := productQ sq
  let n := productValue sq w
  let q := n/pallas
  let r := n%pallas
  have prime : 0<pallas := by decide
  have bound : pallas<2^255 := by decide
  have roomQ : q < 2^255 := (Nat.div_lt_iff_lt_mul prime).mpr
    (Nat.mul_lt_mul_of_lt_of_le (left.trans bound) right.le prime)
  have position : 0<pin := by cases sq <;> decide
  obtain ⟨v,kv,good⟩ := divisionRegion c.block rfl rfl position w one n
    (fun z ext => (productLhs sq z).trans (productKeep sq ext)) roomQ
  refine ⟨v,kv,fun z ext => ?_⟩
  obtain ⟨sat,qz,rz⟩ := good z ext
  refine ⟨?_,qz,?_⟩
  · intro e
    by_cases actual : e.val<c.block.stop.1
    · exact sat e.val (Nat.zero_le _) actual
    · have atGate := List.all_eq_true.mp c.padding (e.val-c.block.stop.1)
        (List.mem_range.mpr (by have := e.isLt;omega))
      rw [show c.block.stop.1+(e.val-c.block.stop.1)=e.val by omega] at atGate
      exact (gateAt_iff atGate z).mpr rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [decode_bit _ _ hi,c.output]
    simp only [Array.getElem?_ofFn,hi,↓reduceDIte,Option.getD_some,parity,Bool.xor_false,BitVec.getLsbD_ofNat,
      decide_true,Bool.true_and]
    have bit := congrArg (fun v : Nat => v.testBit i) rz
    simpa only [ResidueSplit.word,BitVec.testBit_toNat,decode_bit _ _ hi,consecutive,parity,Bool.xor_false] using bit

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
