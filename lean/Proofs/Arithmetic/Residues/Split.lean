import Proofs.Arithmetic.Residues.Leaf.Carry
import Proofs.Arithmetic.Reduction.WitnessTrace
import Circuit.Builder

/-! Every residue tree in the deployed pair schedule splits a 2k-bit word.
The cyclic child has k bits and computes the input modulo 2^k−1; the all-one
representation of zero is permitted where the end-around carry requires it. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueSplit
open PackedAdder Reduction ResidueCarry

def word (w : Nat → Bool) (p k : Nat) := (decode w (consecutive p) k).toNat

private theorem halfWord (w : Nat → Bool) (p k : Nat) :
    word w p (2*k) = word w p k + 2^k*word w (p+k) k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (show word w p k < 2^k from (decode w (consecutive p) k).isLt)]
  by_cases small : i < k
  · simp only [small,↓reduceIte,word,BitVec.testBit_toNat,decode_bit _ _ small,decode_bit _ _ (show i < 2*k by omega)]
  · simp only [small,↓reduceIte,word,BitVec.testBit_toNat]
    by_cases bound : i < 2*k
    · rw [decode_bit _ _ bound,decode_bit _ _ (show i-k < k by omega)]
      simp [consecutive,show p+k+(i-k)=p+i by omega]
    · rw [BitVec.getLsbD_of_ge _ i (by omega),BitVec.getLsbD_of_ge _ (i-k) (by omega)]

def check (body : ChipBody) (e p r k : Nat) :=
  checked body e k false (consecutive p) (consecutive (p+k)) (consecutive r)

theorem soundOfSegment {body : ChipBody} {e p r k : Nat} (ok : check body e p r k) (hk : 0 < k)
    {w : Nat → Bool} (unit : w 0 = true) (all : ∀ j<k, HoldsAt body w (e+j)) :
    word w r k % (2^k-1) = word w p (2*k) % (2^k-1) := by
  obtain ⟨c,eqn⟩ := (packed_iff ok hk w unit).mp all
  change word w p k + word w (p+k) k+c.toNat = word w r k+2^k*(ResidueCarry.flip false c).toNat at eqn
  simp only [ResidueCarry.flip,Bool.false_xor] at eqn
  rw [halfWord,show 2^k*word w (p+k) k = (2^k-1)*word w (p+k) k + word w (p+k) k by
    rw [←Nat.succ_mul]; congr 1;have := Nat.two_pow_pos k;omega]
  rw [show word w p k + ((2^k-1)*word w (p+k) k + word w (p+k) k) =
    (word w p k + word w (p+k) k) + (2^k-1)*word w (p+k) k by omega,Nat.add_mul_mod_self_left]
  cases c with
  | false => simpa using congrArg (· % (2^k-1)) eqn.symm
  | true =>
    simp only [Bool.toNat_true,Nat.mul_one] at eqn
    have pos := Nat.two_pow_pos k
    rw [show word w p k + word w (p+k) k = word w r k + (2^k-1) by omega,Nat.add_mod_right]

theorem sound {body : ChipBody} {e p r k : Nat} (ok : check body e p r k) (hk : 0 < k)
    {w : Nat → Bool} (unit : w 0 = true) (sat : body.LocalHolds w) :
    word w r k % (2^k-1) = word w p (2*k) % (2^k-1) := by
  have all (j : Nat) (hj : j < k) : HoldsAt body w (e+j) := by
    have hi := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
    have he : e+j < 64*body.packets := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hi).1).1).1 |> of_decide_eq_true
    exact sat ⟨e+j,he⟩
  exact soundOfSegment ok hk unit all

theorem complete {body : ChipBody} {e p r k : Nat} (ok : check body e p r k) (hk : 0 < k)
    (before : p+2*k ≤ r) (w : Nat → Bool) (one : w 0 = true) :
    ∃ v, Agree r w v ∧ ∀ z, Agree (r+k) v z → ∀ j < k, HoldsAt body z (e+j) := by
  let s := word w p k + word w (p+k) k
  let m := 2^k-1
  let value := if s ≤ m then s else s-m
  have a := (decode w (consecutive p) k).isLt
  have b := (decode w (consecutive (p+k)) k).isLt
  change word w p k < 2^k at a
  change word w (p+k) k < 2^k at b
  have small : value < 2^k := by dsimp [value,s,m];split <;> omega
  let v := install w r value
  have keep := install_keep w r value
  refine ⟨v,keep,fun z az => ?_⟩
  have old := agree_trans keep (agree_lower az (by omega))
  have unit := (old 0 (by omega)).symm.trans one
  apply (packed_iff ok hk z unit).mpr
  have same (start : Nat) (bound : start+k ≤ r) : word z start k = word w start k := by
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false,old _ (by omega : start+i < r)]
  have actual : word z r k = value := by
    simp only [word,installed (p := r) (n := k) (x := value) az,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  change ∃ c : Bool, word z p k + word z (p+k) k + c.toNat = word z r k + 2^k*(ResidueCarry.flip false c).toNat
  rw [actual,same p (by omega),same (p+k) (by omega)]
  change ∃ c : Bool, s + c.toNat = value + 2^k*(ResidueCarry.flip false c).toNat
  by_cases low : s ≤ m
  · exact ⟨false,by simp [value,low,ResidueCarry.flip]⟩
  · exact ⟨true,by simp [value,low,ResidueCarry.flip,m]; dsimp [m] at low; omega⟩

/-- Physical candidates from the integer hint metadata. Gate checks separately
verify every bit relation, so the hinted residue is never trusted. -/
structure Site where
  e : Nat
  input : Nat
  result : Nat
  width : Nat
  deriving Inhabited

def locate (chip : ChipDef) : Option (Array Site) := do
  let mut wanted : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  for step in chip.steps do
    if let .mersenneFold out x n k := step then
      if n == 2*k then wanted := wanted.insert (x+k,out) (x,k)
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut sites := #[]
  for e in [:64*chip.body.packets] do
    if let #[high,out] := chip.body.localB.pins e then
      let key := (high,out)
      if let some (x,k) := wanted[key]? then
        if !seen.contains key && check chip.body e x out k then
          seen := seen.insert key
          sites := sites.push ⟨e,x,out,k⟩
  guard (seen.size == wanted.size)
  return sites

end Ironwood.R1CS.Circuit.JoinSplit.ResidueSplit
