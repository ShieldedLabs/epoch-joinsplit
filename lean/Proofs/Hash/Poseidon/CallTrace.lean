import Proofs.Hash.Poseidon.FieldWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open PackedAdder Matrix PointFrame Reduction
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

theorem Op.resultSize (o : Op) (start : Nat) (values : Array F) :
    (o.results start).size=(o.eval values).size := by cases o <;> simp [Op.results,Op.eval]

private theorem splitMatches {w pins out xs ys} (eqn : Matches w (pins++out) (xs++ys)) (size : pins.size=xs.size) :
    Matches w pins xs ∧ Matches w out ys := by
  unfold Matches at *
  simp only [Array.map_append] at eqn
  have sz : (pins.map (natAt w)).size=(xs.map (·.val)).size := by simpa using size
  exact Array.append_inj eqn sz

/-- The local gates already construct a complete register file. Reading its
disjoint prefixes recovers each child operation's arguments and return words
at the cursor before that operation, including fixed-coefficient products. -/
def CallTrace (w : Nat → Bool) : List Op → Cursor → Array F → Prop
  | [],s,vs => Matches w s.regs vs
  | o::os,s,vs => Matches w s.regs vs ∧ Matches w (o.results s.pin) (o.eval vs) ∧ CallTrace w os (s.next o) (vs++o.eval vs)

theorem callTrace {w} (ops : List Op) (s : Cursor) (vs : Array F) (size : s.regs.size=vs.size)
    (registers : Matches w (ops.foldl Cursor.next s).regs (run ops vs)) : CallTrace w ops s vs := by
  induction ops generalizing s vs with
  | nil => exact registers
  | cons o os ih =>
    have dim : (s.next o).regs.size=(vs++o.eval vs).size := by simp only [Cursor.next,Array.size_append,size,o.resultSize s.pin vs]
    have rem := ih (s.next o) (vs++o.eval vs) dim registers
    have before : Matches w (s.next o).regs (vs++o.eval vs) := by cases os with
      | nil => exact rem
      | cons head tail => exact rem.1
    obtain ⟨current,result⟩ := splitMatches before size
    exact ⟨current,result,rem⟩

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
