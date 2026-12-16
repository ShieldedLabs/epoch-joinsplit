import Proofs.Arithmetic.Residues.Leaf.Export

/-! Lift either checked paired residue back to its full 255- or 257-bit
field operand. The shared first folding modulus is exactly the product of
the positive and negative terminal moduli. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PastaResidues

def pairModulus (j : Nat) (neg : Bool) := if neg then 2^j+1 else 2^j-1

theorem pairFactor (j : Nat) : 2^(2*j)-1 = (2^j-1)*(2^j+1) := by
  rw [show 2*j=j+j by omega,Nat.pow_add,Nat.sub_mul]
  have h := Nat.two_pow_pos j
  generalize 2^j = b at *
  rw [Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

def Tree.check (t : Tree) (body : ChipBody) (x : Span) (j : Nat) := Id.run do
  let w := t.wide
  let c := t.cyclic
  return (0 < j && w.input == x.pin && w.bits == x.bits && w.k == 2*j &&
    c.input == w.result && c.width == j) &&
    ResidueFold.wideCheck body w.gate x.pin w.result x.bits (2*j) &&
    ResidueSplit.check body c.e w.result c.result j &&
    negaSplit body (c.e+j) w.result (c.result+j) j

theorem Tree.sound {t : Tree} {body : ChipBody} {x : Span} {j : Nat} (ok : t.check body x j)
    {w : Nat → Bool} (one : w 0=true) (sat : body.LocalHolds w) (neg : Bool) :
    Nat.ModEq (pairModulus j neg) (x.read w) ((t.span neg).read w) := by
  simp only [Tree.check,Id.run_pure,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨pos,inp⟩,sz⟩,width⟩,src⟩,last⟩,wide⟩,cyclic⟩,negative⟩ := ok
  have h := ResidueFold.wide_sound wide one sat
  rw [pairFactor] at h
  cases neg with
  | false =>
    have h' := ResidueSplit.sound cyclic pos one sat
    simpa [Tree.span,Span.read,pairModulus,last] using (h.of_dvd (dvd_mul_right _ _)).trans h'.symm
  | true =>
    have h' := negaSplit_sound negative one sat
    simpa [Tree.span,Span.read,pairModulus,last] using (h.of_dvd (dvd_mul_left _ _)).trans h'

theorem Span.truncate {s : Span} (w : Nat → Bool) {n : Nat} (hn : n ≤ s.bits) :
    Nat.ModEq (2^n) (s.read w) (({s with bits := n} : Span).read w) := by
  let v := PackedAdder.decode w (PackedAdder.consecutive s.pin) s.bits
  let lo := PackedAdder.decode w (PackedAdder.consecutive s.pin) n
  have eqn : v.setWidth n = lo := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [v,lo,BitVec.getLsbD_setWidth,decide_eq_true hi,Bool.true_and,PackedAdder.decode_bit _ _ hi,
      PackedAdder.decode_bit _ _ (show i<s.bits by omega)]
  have bytes := congrArg BitVec.toNat eqn
  simp only [BitVec.toNat_setWidth] at bytes
  change v.toNat%2^n = lo.toNat%2^n
  rw [bytes,Nat.mod_eq_of_lt lo.isLt]
end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
