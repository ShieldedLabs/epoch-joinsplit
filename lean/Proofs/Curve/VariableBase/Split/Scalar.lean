import Proofs.Curve.VariableBase.Split.Correctness

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit
open PackedAdder Integer BinaryWords PointSelectors PointFrame
open PoseidonProof (natAt)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (coefficient)
set_option maxRecDepth 8192

theorem partBound (w : Nat → Bool) (pin : Nat) : -(2^65) ≤ part w pin ∧ part w pin ≤ 2^65 := by
  have b := value_lt w (pins pin 65)
  rw [show (pins pin 65).size=65 by simp [pins],←prefixValue] at b
  have e := Bool.toNat_le (w (pin+65))
  unfold part offset
  omega

private theorem scalarRelation (w : Nat → Bool) (m : Nat) (mr : m=lambda*natAt w 1%p)
    (same : posValue w m%p=negValue w m%p) :
    coefficient (part w 256) (part w 322) ≡
      (natAt w 1:Int)*coefficient (part w 388) (part w 454) [ZMOD (RecoveryJoinSplit.scalarModulus:Int)] := by
  change _ ≡ _ [ZMOD (p:Int)]
  have sides : ((posValue w m : Nat):Int) ≡ ((negValue w m : Nat):Int) [ZMOD (p:Int)] := by
    simpa only [Int.ModEq,←Int.natCast_mod] using congrArg (fun n : Nat => (n:Int)) same
  have lambdaK : (m:Int) ≡ (natAt w 1:Int)*lambda [ZMOD (p:Int)] := by
    rw [mr,Int.ModEq,Int.natCast_mod,Int.natCast_mul,Int.emod_emod,mul_comm]
  apply Int.modEq_iff_dvd.mpr
  have side := Int.modEq_iff_dvd.mp sides
  have product := dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp lambdaK) (part w 454)
  apply (dvd_add side product).trans (dvd_of_eq ?_)
  unfold posValue negValue coefficient part offset
  push_cast
  ring

def zeroBits (pin : Nat) := (List.range 64).map fun i => [0,pin+i]

structure Flags where
  a : ProductTree
  b : ProductTree

def Flags.check (f : Flags) (body : ChipBody) (e z : Nat) :=
  f.a.checkLeaves body (zeroBits 388) && f.b.checkLeaves body (zeroBits 454) &&
  gateAt body e [453] [452] [z] && gateAt body (e+64) [z] f.a.output [z+64] &&
  gateAt body (e+65) [519] [518] [z+65] && gateAt body (e+129) [z+65] f.b.output [z+129] &&
  gateAt body (e+130) [z+64] [z+129] [z+130] && gateAt body (e+131) [0] [z+130] []

private theorem zeroPart {w : Nat → Bool} (one : w 0=true) {pin : Nat} (h : part w pin=0) :
    w (pin+65)=true ∧ w (pin+64)=true ∧ (zeroBits pin).all (parity w) = true := by
  have flag := Bool.toNat_le (w (pin+65))
  have value : digits w pin 65=2^64 ∧ (w (pin+65)).toNat=1 := by unfold part offset at h; omega
  have digitBit (i : Nat) (hi : i<65) : w (pin+i) = (2^64:Nat).testBit i := by
    have eqn := congrArg (fun v : Nat => v.testBit i) value.1
    simpa only [prefixValue,bit_value,pins_bit pin 65 i hi,parity,Bool.xor_false] using eqn
  constructor
  · cases hh : w (pin+65) <;> simp_all
  constructor
  · exact (digitBit 64 (by decide)).trans (by decide)
  · simp only [zeroBits,List.all_map,List.all_eq_true,List.mem_range,Function.comp_apply]
    intro i hi
    have zero : (2^64:Nat).testBit i=false := by
      rw [Nat.testBit_two_pow];simp [show 64≠i by omega]
    simp [parity,one,(digitBit i (by omega)).trans zero]

theorem Flags.nonzero {f : Flags} {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true)
    {e z} (cert : f.check body e z) : ¬(part w 388=0 ∧ part w 454=0) := by
  rintro ⟨za,zb⟩
  obtain ⟨al,atop,abits⟩ := zeroPart one za
  obtain ⟨bl,btop,bbits⟩ := zeroPart one zb
  simp only [check,Bool.and_eq_true,and_assoc] at cert
  obtain ⟨ta,tb,goA,zeroA,goB,zeroB,both,no⟩ := cert
  have a := (ProductTree.matches_sound sat ta).trans abits
  have b := (ProductTree.matches_sound sat tb).trans bbits
  have t := gateAt_sound goA sat
  have u := gateAt_sound goB sat
  change w 453=true at al
  change w 452=true at atop
  change w 519=true at bl
  change w 518=true at btop
  simp only [parity,al,atop,bl,btop,Bool.xor_false,Bool.true_and] at t u
  have xx := gateAt_sound zeroA sat
  have yy := gateAt_sound zeroB sat
  simp only [parity,Bool.xor_false,←t,←u,a,b,Bool.true_and] at xx yy
  have kill := gateAt_sound both sat
  have final := gateAt_sound no sat
  simp_all [parity]

structure Scalar (w : Nat → Bool) : Prop where
  equation : coefficient (part w 256) (part w 322) ≡
    (natAt w 1:Int)*coefficient (part w 388) (part w 454) [ZMOD (RecoveryJoinSplit.scalarModulus:Int)]
  nonzero : ¬(part w 388=0 ∧ part w 454=0)

def check (b : ChipBody) (out : Bus) : Option (PLift (∀ w, b.LocalHolds w → w 0=true → Scalar w)) := do
  let s ← sides b
  let a ← FourInteger.reduce b s.after s.pos
  let d ← FourInteger.reduce b a.after s.neg
  let e := d.after.gate+255
  let z := d.after.pin
  let f : Flags := ⟨←ProductTree.locate b (e+1) (zeroBits 388),←ProductTree.locate b (e+66) (zeroBits 454)⟩
  if h : equalWhen b d.after.gate 0 a.remPin d.remPin ∧ f.check b e z ∧ out=pins 256 264 then
    return ⟨by
      intro w sat one
      have pairs := congrArg BitVec.toNat (equalWhen_sound sat h.1 one)
      change natAt w a.remPin=natAt w d.remPin at pairs
      rw [a.meaning w sat one,d.meaning w sat one,s.positive w sat one,s.negative w sat one] at pairs
      exact ⟨scalarRelation w _ rfl pairs,f.nonzero sat one h.2.1⟩⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit
