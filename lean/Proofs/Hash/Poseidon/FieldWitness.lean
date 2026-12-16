import Proofs.Hash.Poseidon.Round.Operands
import Proofs.Arithmetic.Field.ProductConnection

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open PackedAdder Reduction PointFrame Matrix ResidueIdentity
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

/-- A field child frame constructed from canonical field operands. Constant
multipliers therefore use the same theorem as a register-to-register call. -/
structure FieldWords (d : ChipDef) (sq : Bool) (x y : F) (w : Nat → Bool) : Prop where
  gates : d.body.LocalHolds w
  unit : w 0=true
  left : Reads w 1 x
  right : sq=false → Reads w 256 y
  returns : ∀ k : Fin 255, parity w (d.output[k.val]?.getD #[]).toList=(x*(if sq then x else y)).val.testBit k.val
  squares : BinaryWords.Toom.SquareCalls d w

theorem fieldWords {C sq} (p : PortProduct C sq) (x y : F) : ∃ w, FieldWords p.chip sq x y w := by
  let product := x*(if sq then x else y)
  let data := #[x,y,product]
  let parent := inputWords data
  have first : Reads parent 1 x := inputWords_read data 0 (by change _<3;decide)
  have second : Reads parent 256 y := inputWords_read data 1 (by change _<3;decide)
  have result : Reads parent 511 product := inputWords_read data 2 (by change _<3;decide)
  obtain ⟨w,checked,children⟩ := p.make first second result
  exact ⟨w,checked.holds,checked.unit,PositionalPorts.readsOfBits (fun k hk => (checked.left ⟨k,hk⟩).trans (readBit first hk)),
    fun h => PositionalPorts.readsOfBits (fun k hk => (checked.right h ⟨k,hk⟩).trans (readBit second hk)),
    fun k => (checked.output k).trans (readBit result k.isLt),children⟩

structure MatrixWriter (C : ChipCircuit) where
  member : GroupMember C
  definition : ChipDef
  mix : M
  build : ∀ v : V, ∃ w, w 0=true ∧ member.group.body.LocalHolds w ∧
    (∀ i : Fin 3, Reads w (1+255*i.val) (v i)) ∧
    ∀ i : Fin 3, (outputWord definition w i).toNat=((mix *ᵥ v) i).val

def matrixWriter {C m} (member : GroupMember C) (d : ChipDef) (plans : Nat → ResidueIdentity.Schedule)
    (batch : BatchRegion member.group.body 0 766 2302 matrixArgs)
    (correct : (Arithmetic.matrix m).certified member.group.body plans) (out : (Arithmetic.matrix m).usesReturns d) : MatrixWriter C :=
  ⟨member,d,m,by
    intro v
    let input := #[v 0,v 1,v 2]
    let w := inputWords input
    have reads (i : Fin 3) : Reads w (1+255*i.val) (v i) := by
      fin_cases i
      · exact inputWords_read input 0 (by change 0<3;decide)
      · exact inputWords_read input 1 (by change 1<3;decide)
      · exact inputWords_read input 2 (by change 2<3;decide)
    let vals := fun i => v (Fin.ofNat 3 i)
    have port (i) (hi : i<3) : natAt w (operandPin i)=(vals i).val := by
      let f : Fin 3 := ⟨i,hi⟩
      have eqn : Fin.ofNat 3 i=f := Fin.ext (Nat.mod_eq_of_lt hi)
      simpa only [vals,eqn,Reads,natAt,operandPin] using reads f
    obtain ⟨u,keep,done⟩ := matrixFrame_complete (d:={d with body:=member.group.body}) batch correct out w (inputWords_unit input) vals port
    obtain ⟨gates,output⟩ := done u (fun _ _ => rfl)
    refine ⟨u,(keep 0 (by decide)).symm.trans (inputWords_unit _),gates,fun i => ?_,fun i => ?_⟩
    · exact (preserveWord keep (by have := i.isLt;omega : (1+255*i.val)+255≤766)).trans (reads i)
    · have vec : ![vals 0,vals 1,vals 2]=v := funext fun j => by fin_cases j <;> rfl
      simpa only [outputWord,Arithmetic.value,vec,Fin.ofNat_val_eq_self] using output i⟩

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
