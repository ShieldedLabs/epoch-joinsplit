import Proofs.Curve.VariableBase.Split.Reduction
import Proofs.Curve.Addition.Chord.SlopeWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit.Writer
open PackedAdder Reduction BinaryWords Integer PointFrame PointSelectors
open PoseidonProof (natAt)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (coefficient)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Restrict a local program to its first n gates, retaining the packet dimensions.
This lets the existing arithmetic decoders be applied before the final assertions. -/
def cut (m : CSR) (n : Nat) : CSR :=
  ⟨Array.ofFn (fun i : Fin (n+1) => m.offsets[i.val]?.getD 0),m.columns⟩

def truncated (b : ChipBody) (n : Nat) : ChipBody :=
  { b with localA := cut b.localA n, localB := cut b.localB n, localC := cut b.localC n }

theorem prefixHolds {b z n} (h : PrefixHolds b z n) : (truncated b n).LocalHolds z := by
  intro i
  have mat (s) : (truncated b n).csr s = cut (b.csr s) n := by cases s <;> rfl
  by_cases lo : i.val<n
  · have eq (s) : (truncated b n).evalLocal s z i.val=b.evalLocal s z i.val := by
      simp [ChipBody.evalLocal,mat,CSR.pins,cut,lo,show i.val<n+1 by omega]
    rw [eq,eq,eq]
    exact h _ lo
  · have empty (s) : (truncated b n).evalLocal s z i.val=false := by
      simp [ChipBody.evalLocal,mat,CSR.pins,cut,Array.getElem?_ofFn,lo]
    rw [empty,empty,empty];rfl

theorem samePart {u z} (h : Agree 520 u z) (a : Nat) (ha : a+65<520) : part u a=part z a := by
  have digitsEq (n) (hn : n≤65) : digits u a n=digits z a n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [digits,digits,ih (by omega),h _ (by omega)]
  rw [part,part,digitsEq _ le_rfl,h _ ha]

theorem transport {u z} (h : Agree 520 u z) (valid : Scalar u) : Scalar z := by
  have k : natAt u 1=natAt z 1 := by
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Canonical.value,decode_bit _ _ hi,consecutive,parity,h (1+i) (by omega)]
  have eq := valid.equation
  have nz := valid.nonzero
  rw [k,samePart h 256 (by decide),samePart h 322 (by decide),samePart h 388 (by decide),samePart h 454 (by decide)] at eq
  rw [samePart h 388 (by decide),samePart h 454 (by decide)] at nz
  exact ⟨eq,nz⟩

theorem residues {w} (valid : Scalar w) (m : Nat) (mr : m=lambda*natAt w 1%p) :
    posValue w m%p=negValue w m%p := by
  have lambdaK : (m:Int) ≡ (natAt w 1:Int)*lambda [ZMOD (p:Int)] := by
    rw [mr,Int.ModEq,Int.natCast_mod,Int.natCast_mul,Int.emod_emod,mul_comm]
  have product := dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp lambdaK) (part w 454)
  have sides : (posValue w m:Int) ≡ (negValue w m:Int) [ZMOD (p:Int)] := by
    apply Int.modEq_iff_dvd.mpr
    have relation : (p:Int) ∣ _ := Int.modEq_iff_dvd.mp valid.equation
    apply (dvd_sub relation product).trans (dvd_of_eq ?_)
    unfold posValue negValue coefficient part offset
    push_cast
    ring
  exact_mod_cast (show ((posValue w m%p:Nat):Int) = ((negValue w m%p:Nat):Int) by
    rw [Int.natCast_mod,Int.natCast_mod];exact sides)

theorem partZero {w : Nat → Bool} (unit : w 0=true) {pin : Nat} (lo : w (pin+65)=true)
    (top : w (pin+64)=true) (bits : (zeroBits pin).all (parity w)=true) : part w pin=0 := by
  have low (i) (hi : i<64) : w (pin+i)=false := by
    have v := List.all_eq_true.mp bits _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    simpa [parity,unit] using v
  have zeros (n) (hn : n≤64) : digits w pin n=0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [digits,ih (by omega),low n (by omega)]
  unfold part
  rw [show 65=64+1 by rfl,digits,zeros _ le_rfl,top,lo]
  decide

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit.Writer
