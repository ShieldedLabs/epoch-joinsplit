import Proofs.Arithmetic.Field.Add
import Proofs.Arithmetic.Reduction.WitnessTrace

/-! Honest witness construction for the packed Pallas addition repeated in
each ordinary Poseidon round, in the tuned basis changes and the fused round. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.FieldAdd
open PackedAdder Reduction

theorem read_keep {a b limit x width} (h : Agree limit a b) (enough : x+width ≤ limit) :
    decode a (consecutive x) width = decode b (consecutive x) width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false,h (x+i) (by omega)]

private theorem sameNat {z : Nat → Bool} {start value : Nat}
    (h : (Canonical.value z start).toNat = value) :
    decode z (consecutive start) 255 = BitVec.ofNat 255 value := by
  rw [← h]
  simp [Canonical.value,BitVec.ofNat_toNat]

/-- The first adder reserves 256 bits, the biased adder takes 257 and the
multiplexer takes 255. Later allocations can change pins above this block
without disturbing any of its gates. -/
theorem completeWith {body : ChipBody} {e x s p : Nat} {y : PinWord}
    (checked : checkWith body e x y s (s+256) (s+513) p) (small : p ≤ 2^255)
    (w : Nat → Bool) (unit : w 0 = true) (xBefore : x+255 ≤ s) (readRight : ∀ z, Agree s w z → decode z y 256=decode w y 256)
    (a b : Nat) (av : (Canonical.value w x).toNat = a) (bv : (decode w y 256).toNat = b)
    (ha : a < p) (hb : b < p) :
    ∃ v, Agree s w v ∧ ∀ z, Agree (s+768) v z →
      (Canonical.value z (s+513)).toNat = (a+b)%p ∧ ∀ i < 768, HoldsAt body z (e+i) := by
  obtain ⟨⟨first,second⟩,muxes⟩ := (Bool.and_eq_true_iff.mp checked).imp_left Bool.and_eq_true_iff.mp
  let sum := a+b
  let biased := sum+(2^256-p)
  let wanted := sum%p
  let v1 := install w s sum
  let v2 := install v1 (s+256) biased
  let v := install v2 (s+513) wanted
  have h1 : Agree s w v1 := install_keep w s sum
  have h2 : Agree (s+256) v1 v2 := install_keep v1 (s+256) biased
  have h3 : Agree (s+513) v2 v := install_keep v2 (s+513) wanted
  have keep := agree_trans h1 (agree_trans (agree_lower h2 (by omega)) (agree_lower h3 (by omega)))
  refine ⟨v,keep,fun z ext => ?_⟩
  have k3 : Agree (s+513) v2 z := agree_trans h3 (agree_lower ext (by omega))
  have k2 : Agree (s+256) v1 z := agree_trans h2 (agree_lower k3 (by omega))
  have k1 : Agree s w z := agree_trans h1 (agree_lower k2 (by omega))
  have one := (k1 0 (by omega)).symm.trans unit
  have left := (read_keep k1 xBefore).symm.trans (sameNat av)
  have right : decode z y 256=BitVec.ofNat 256 b := by
    simp only [readRight z k1,←bv,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have sv := installed (p := s) (n := 256) (x := sum) (w := w) k2
  have dv := installed (p := s+256) (n := 257) (x := biased) (w := v1) (by simpa [Nat.add_assoc] using k3)
  have rv := installed (z := z) (p := s+513) (n := 255) (x := wanted) (w := v2) (by simpa [Nat.add_assoc] using ext)
  have bound : sum < 2^256 := by dsimp [sum];omega
  have boundR := (Nat.mod_lt sum (by omega : 0<p)).trans_le small
  constructor
  · change (decode z (consecutive (s+513)) 255).toNat = _
    rw [rv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt boundR]
  · intro i hi
    by_cases lo : i < 256
    · apply checkAdder_complete first one _ _ lo
      rw [decodePadded,left,right,sv,BitVec.setWidth_ofNat_of_le_of_lt
        (by decide : 255 ≤ 256) (by omega : a < 2^255),BitVec.ofNat_add]
    by_cases mid : i < 513
    · have eqn : e+i = (e+256)+(i-256) := by omega
      rw [eqn]
      apply checkAdder_complete second one _ _ (by omega)
      rw [decodePadded,decodeLiteral one,sv,dv,BitVec.setWidth_ofNat_of_le_of_lt
        (by decide : 256 ≤ 257) bound,BitVec.ofNat_add]
    · let k : Nat := i-513
      have hk : k < 255 := by dsimp [k]; omega
      rw [show e+i = e+513+k by dsimp [k]; omega]
      apply (gateAt_iff (List.all_eq_true.mp muxes k (List.mem_range.mpr hk)) z).mpr
      have read {st n v j} (word : decode z (consecutive st) n = BitVec.ofNat n v) (hj : j < n) :
          z (st+j) = v.testBit j := by
        have bit := congrArg (fun (x : BitVec n) => x.getLsbD j) word
        simpa only [decode_bit _ _ hj,BitVec.getLsbD_ofNat,decide_eq_true hj,Bool.true_and,
          consecutive,parity,Bool.xor_false] using bit
      have shift := read dv (j := 256) (by decide)
      simp only [parity,Bool.xor_false,shift,read rv hk,read sv (j := k) (by omega),read dv (j := k) (by omega)]
      by_cases high : p ≤ sum
      · have eqn : biased = 2^256 + (sum-p) := by dsimp [biased];omega
        have value : wanted = sum-p := by
          dsimp [wanted,sum] at *
          rw [Nat.mod_eq_sub_mod high,Nat.mod_eq_of_lt (by omega)]
        have top : biased.testBit 256 := by
          rw [eqn,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega : sum-p < 2^256)]
          rfl
        have low (i : Nat) (hi : i < 256) : biased.testBit i = (sum-p).testBit i := by
          rw [eqn,show 2^256 + (sum-p) = 2^256*1 + (sum-p) by omega,
              Nat.testBit_two_pow_mul_add 1 (by omega : sum-p < 2^256),ite_eq_left hi]
        simp [top,low k (by omega),value,Bool.xor_comm]
      · have noCarry : biased.testBit 256 = false := Nat.testBit_lt_two_pow (by dsimp [biased];omega)
        simp [noCarry,wanted,Nat.mod_eq_of_lt (by omega : sum < p)]

theorem complete {body : ChipBody} {e x y s p : Nat}
    (checked : check body e x y s (s+256) (s+513) p) (small : p ≤ 2^255)
    (w : Nat → Bool) (unit : w 0 = true) (xBefore : x+255 ≤ s) (yBefore : y+255 ≤ s)
    (a b : Nat) (av : (Canonical.value w x).toNat = a) (bv : (Canonical.value w y).toNat = b)
    (ha : a < p) (hb : b < p) :
    ∃ v, Agree s w v ∧ ∀ z, Agree (s+768) v z →
      (Canonical.value z (s+513)).toNat = (a+b)%p ∧ ∀ i < 768, HoldsAt body z (e+i) := by
  apply completeWith checked small w unit xBefore _ a b av _ ha hb
  · intro z h
    rw [decodePadded,decodePadded,read_keep h yBefore]
  · rw [decodePadded,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := (Canonical.value w y).isLt;change (Canonical.value w y).toNat<2^256;omega)]
    exact bv

/-- Constant operands read only the shared affine unit. -/
theorem completeLiteral {body : ChipBody} {e x b s p : Nat} (ok : checkWith body e x (literal b) s (s+256) (s+513) p)
    (small : p≤2^255) (w : Nat → Bool) (unit : w 0=true) (before : x+255≤s)
    (a : Nat) (av : (Canonical.value w x).toNat=a) (ha : a<p) (hb : b<p) :
    ∃ v, Agree s w v ∧ ∀ z, Agree (s+768) v z →
      (Canonical.value z (s+513)).toNat=(a+b)%p ∧ ∀ i<768, HoldsAt body z (e+i) := by
  apply completeWith ok small w unit before _ a b av _ ha hb
  · intro z h
    rw [decodeLiteral ((h 0 (by omega)).symm.trans unit),decodeLiteral unit]
  · rw [decodeLiteral unit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

end Ironwood.R1CS.Circuit.JoinSplit.FieldAdd
