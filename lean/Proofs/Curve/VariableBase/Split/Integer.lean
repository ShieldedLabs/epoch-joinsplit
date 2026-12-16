import Proofs.Curve.VariableBase.Split.Babai

/-! Exact products and reductions in the four-way GLV scalar witness check. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourInteger
open BinaryWords PackedAdder Integer
open PoseidonProof (natAt)
set_option maxRecDepth 8192

def unsigned (w : Nat → Bool) (pin bits : Nat) := value w (pins pin bits)

structure Expr (b : ChipBody) (f : (Nat → Bool) → Nat) extends BinaryWords.Result where
  meaning : ∀ w, b.LocalHolds w → w 0=true → value w bus=f w

def coefficient (c n : Nat) := ResidueCompress.weighted n fun i => (c.testBit i).toNat

theorem coefficient_full (c n : Nat) (small : c<2^n) : coefficient c n=c := by
  obtain ⟨bound,bits⟩ := ResidueCompress.weighted_bits n c.testBit
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<n
  · exact bits _ h
  · have hi : 2^n≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow (bound.trans_le hi)).trans (Nat.testBit_lt_two_pow (small.trans_le hi)).symm

def constMul (b : ChipBody) (s : Cursor) (src : Bus) (c : Nat) : (n : Nat) →
    Option (Expr b fun w => coefficient c n*value w src)
  | 0 => some ⟨⟨s,#[]⟩,by simp [coefficient,ResidueCompress.weighted]⟩
  | n+1 => do
    let old ← constMul b s src c n
    if h : c.testBit n then
      let a ← shiftAdd b old.after src n old.bus
      return ⟨a.toResult,by
        intro w sat one
        rw [a.meaning w sat one,old.meaning w sat one]
        change _=(coefficient c n+2^n*(c.testBit n).toNat)*_
        rw [h];simp only [Bool.toNat_true,Nat.mul_one,Nat.add_mul,Nat.add_comm]⟩
    else return ⟨old.toResult,by
      intro w sat one
      rw [old.meaning w sat one]
      change _=(coefficient c n+2^n*(c.testBit n).toNat)*_
      simp [h]⟩

def gated (b : ChipBody) (s : Cursor) (src bits maskPin : Nat) :
    Option (Expr b fun w => unsigned w src bits*(w maskPin).toNat) := do
  if h : (List.range bits).all (fun i => gateAt b (s.gate+i) [maskPin] [src+i] [s.pin+i]) then
    return ⟨⟨⟨s.gate+bits,s.pin+bits⟩,pins s.pin bits⟩,by
      intro w sat _
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i<bits
      · have e := gateAt_sound (List.all_eq_true.mp h i (List.mem_range.mpr hi)) sat
        simp only [parity,Bool.xor_false] at e
        cases eqn : w maskPin <;> simp [eqn,unsigned,bit_value,pins_bit _ _ _ hi,parity] at e ⊢ <;> first | exact e | exact e.symm
      · have hs := value_lt w (pins src bits)
        have hd := value_lt w (pins s.pin bits)
        rw [show (pins src bits).size=bits by simp [pins]] at hs
        rw [show (pins s.pin bits).size=bits by simp [pins]] at hd
        have hr : 2^bits ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)
        cases eqn : w maskPin <;> simp [unsigned,Nat.testBit_lt_two_pow (hd.trans_le hr),Nat.testBit_lt_two_pow (hs.trans_le hr)]⟩
  else none

def mul (b : ChipBody) (s : Cursor) (src bits factor : Nat) : (n : Nat) →
    Option (Expr b fun w => unsigned w src bits*digits w factor n)
  | 0 => some ⟨⟨s,#[]⟩,by simp [digits]⟩
  | n+1 => do
    let a ← mul b s src bits factor n
    let g ← gated b a.after src bits (factor+n)
    let u ← shiftAdd b g.after g.bus n a.bus
    return ⟨u.toResult,by
      intro w sat one
      rw [u.meaning w sat one,a.meaning w sat one,g.meaning w sat one,digits]
      ring⟩

private theorem wideValue (w : Nat → Bool) {x : Bus} (size : x.size≤510) :
    BinaryReduction.wide w x=value w x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BinaryReduction.wide,BitVec.testBit_toNat,bit_value]
  by_cases hi : i<510
  · exact decode_bit _ _ hi
  · have outside : 510 ≤ i := by omega
    have ge : x.size ≤ i := by omega
    simp [BitVec.getLsbD_of_ge _ _ outside,bit,Array.getElem?_eq_none ge,parity]

structure Reduced (b : ChipBody) (data : Bus) where
  after : Cursor
  remPin : Nat
  meaning : ∀ w, b.LocalHolds w → w 0=true → natAt w remPin=value w data%Pallas.scalarModulus

def reduce (b : ChipBody) (s : Cursor) (data : Bus) : Option (Reduced b data) := do
  let d := BinaryReduction.finishFor Pallas.scalarModulus s.pin s.gate
  if h : data.size≤510 ∧ BinaryReduction.checkFor b Pallas.scalarModulus s.pin s.gate data then
    return ⟨⟨d.gate+767,d.pin+256⟩,s.pin+255,by
      intro w sat one
      have div := (BinaryReduction.soundFor h.2 (by decide) (by decide) sat one).2
      rw [wideValue w h.1] at div
      exact div⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourInteger
