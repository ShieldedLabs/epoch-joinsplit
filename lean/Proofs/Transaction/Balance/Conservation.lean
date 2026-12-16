import Proofs.Arithmetic.Binary.AddEquations

namespace Ironwood.R1CS.Circuit.JoinSplit

/-- The 66-bit addition checked by jsBalance is equivalent to signed integer
conservation for every four unsigned amounts and every signed 64-bit net. -/
theorem balanceEquations_iff (a b c d net : BitVec 64) :
    addEquations (c.zeroExtend 66 + d.zeroExtend 66) (net.signExtend 66)
      (a.zeroExtend 66 + b.zeroExtend 66) ↔
      (a.toNat : Int) + b.toNat = (c.toNat : Int) + d.toNat + net.toInt := by
  rw [addEquations_iff (by decide)]
  have ext (v : BitVec 64) : v.zeroExtend 66 = BitVec.ofInt 66 (v.toNat : Int) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  simp only [ext, BitVec.signExtend, ← BitVec.ofInt_add]
  constructor
  · intro h
    have hh := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofInt] at hh
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hd := d.isLt
    have hn := BitVec.le_toInt net
    have hm := BitVec.toInt_lt (x := net)
    omega
  · exact congrArg (BitVec.ofInt 66)

/-- The frame has two intermediate sums. Eliminating both from its three
addition relations yields precisely the integer balance statement. -/
theorem balanceFrameEquations_iff (a b c d net : BitVec 64) :
    (∃ old fresh : BitVec 66,
      addEquations (a.zeroExtend 66) (b.zeroExtend 66) old ∧
      addEquations (c.zeroExtend 66) (d.zeroExtend 66) fresh ∧
      addEquations fresh (net.signExtend 66) old) ↔
      (a.toNat : Int) + b.toNat = (c.toNat : Int) + d.toNat + net.toInt := by
  rw [← balanceEquations_iff]
  simp only [addEquations_iff (by decide : 0 < 66)]
  constructor
  · rintro ⟨_, _, rfl, rfl, h⟩
    exact h
  · exact fun h => ⟨_, _, rfl, rfl, h⟩

end Ironwood.R1CS.Circuit.JoinSplit
