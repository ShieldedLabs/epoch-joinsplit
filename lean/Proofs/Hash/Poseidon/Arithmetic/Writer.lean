import Proofs.Hash.Poseidon.OperationWords

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open PackedAdder Matrix PointFrame Reduction CompiledWitness
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

structure ArithmeticWords (kind : Arithmetic) (body : ChipBody) (d : ChipDef) (v : Nat → F) (w : Nat → Bool) : Prop where
  unit : w 0=true
  gates : body.LocalHolds w
  inputs : ∀ j<kind.inputs, Reads w (operandPin j) (v j)
  outputs : ∀ (j : Nat), j<kind.outputs → ∀ k : Fin 255,
    parity w (d.output[255*j+k.val]?.getD #[]).toList=(kind.value v j).val.testBit k.val
  squareCalls : kind=.square → BinaryWords.Toom.SquareCalls d w

structure SquareOrigin {C : ChipCircuit} (member : GroupMember C) (d : ChipDef) where
  ports : PortProduct C true
  group : ports.member.group=member.group
  definition : ports.chip=d

structure ArithmeticWriter (C : ChipCircuit) (kind : Arithmetic) where
  member : GroupMember C
  chip : ChipDef
  make : ∀ v, ∃ w, ArithmeticWords kind member.group.body chip v w
  square : kind=.square → SquareOrigin member chip

def PortProduct.writer {C sq} (p : PortProduct C sq) : ArithmeticWriter C (if sq then .square else .mul) :=
  ⟨p.member,p.chip,by
    intro vals
    obtain ⟨w,h⟩ := fieldWords p (vals 0) (vals 1)
    refine ⟨w,h.unit,p.body ▸ h.gates,?_,?_,fun _ => h.squares⟩
    · cases sq with
      | false =>
        intro j hj
        change j<2 at hj
        obtain rfl|rfl : j=0 ∨ j=1 := by omega
        · exact h.left
        · exact h.right rfl
      | true =>
        intro j hj
        change j<1 at hj
        obtain rfl : j=0 := by omega
        exact h.left
    · intro j hj k
      cases sq with
      | false | true =>
        change j<1 at hj
        obtain rfl : j=0 := by omega
        simpa only [Bool.false_eq_true,ite_false,ite_true,Arithmetic.value,Nat.mul_zero,Nat.zero_add] using h.returns k,by
    cases sq with
    | true => exact fun _ => ⟨p,rfl,rfl⟩
    | false => intro impossible;contradiction⟩

def MatrixWriter.writer {C} (p : MatrixWriter C) : ArithmeticWriter C (.matrix p.mix) :=
  ⟨p.member,p.definition,by
    intro vals
    let v : V := ![vals 0,vals 1,vals 2]
    obtain ⟨w,unit,gates,inputs,output⟩ := p.build v
    refine ⟨w,unit,gates,?_,?_,by simp⟩
    · intro i hi
      change i<3 at hi
      have cases : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases cases with rfl|rfl|rfl
      · exact inputs 0
      · exact inputs 1
      · exact inputs 2
    · intro i hi k
      change i<3 at hi
      let f : Fin 3 := ⟨i,hi⟩
      have eqn := congrArg (fun n : Nat => n.testBit k.val) (output f)
      have index : Fin.ofNat 3 i=f := Fin.ext (Nat.mod_eq_of_lt hi)
      simpa only [outputWord,BitVec.testBit_toNat,decode_bit _ _ k.isLt,Arithmetic.value,index,v,Nat.mul_comm 255] using eqn,by intro impossible;contradiction⟩

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
