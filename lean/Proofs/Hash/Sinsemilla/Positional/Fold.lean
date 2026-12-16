import Proofs.Hash.Sinsemilla.Positional.Parameters

namespace Ironwood.R1CS.Circuit.JoinSplit.ParameterCheck
open RecoveryJoinSplit RecoveryJoinSplit.PallasGroup Function

local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩

/-- Accumulate the position-dependent generator entries from left to right.
The remaining number of digits determines the entry's doubling exponent. -/
def positionSum (generator : Fin 1024 → Point) (acc : Point) : List (Fin 1024) → Point
  | [] => acc
  | d::ds => positionSum generator (acc.add (double^[ds.length] (generator d))) ds

private theorem doubleStep (a s : Point) (ha : a.onCurve) (hs : s.onCurve) (n : Nat) :
    (double^[n+1] a).add (double^[n] s) = double^[n] ((a.add s).add a) := by
  let x := lift a ha
  let y := lift s hs
  have xa : forget x = a := forget_lift a ha
  have ys : forget y = s := forget_lift s hs
  rw [← xa,← ys,← forget_add,← forget_add,doubleIterate,doubleIterate,doubleIterate,← forget_add]
  apply congrArg forget
  rw [nsmul_add,nsmul_add,pow_succ,Nat.mul_two,add_nsmul]
  abel

private theorem foldDigits (p : RecoveryJoinSplit.Parameters) (onCurve : ∀ d, (p.sinsemilla d).onCurve)
    (ds : List (Fin 1024)) (q : Point) (hq : q.onCurve) :
    positionSum p.sinsemilla (double^[ds.length] q) ds =
      ds.foldl (fun a d => (a.add (p.sinsemilla d)).add a) q := by
  induction ds generalizing q with
  | nil => rfl
  | cons d ds ih =>
    simpa only [positionSum,List.length_cons,List.foldl_cons,doubleStep q _ hq (onCurve d)] using
      ih ((q.add (p.sinsemilla d)).add q) (add_onCurve _ _ (add_onCurve _ _ hq (onCurve d)) hq)

private theorem digitBit (chunk : List Bool) (i : Nat) :
    (chunk.foldr (fun (b : Bool) n => b.toNat+2*n) 0).testBit i = (chunk[i]?).getD false := by
  induction chunk generalizing i with
  | nil => simp
  | cons b bs ih =>
    let n := bs.foldr (fun (b : Bool) n => b.toNat+2*n) 0
    cases i with
    | zero =>
      change (b.toNat+2*n).testBit 0 = b
      cases b <;> simp [Nat.testBit_zero]
    | succ i =>
      change (b.toNat+2*n).testBit (i+1) = (bs[i]?).getD false
      rw [Nat.testBit_succ,show (b.toNat+2*n)/2 = n by cases b <;> simp; omega]
      exact ih i

/-- A lookup wired to a chunk with zero padding reads the little-endian
digit used by the statement, including for the note's final six bits. -/
theorem lookupDigit (w : Nat → Bool) (chunk : List Bool)
    (bits : ∀ j : Fin 10, w (1+j.val) = (chunk[j.val]?).getD false) :
    PositionalLookup.readDigit w = chunkDigit chunk := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · have a := PositionalLookup.readInputs w ⟨i,hi⟩
    rw [← a,bits ⟨i,hi⟩]
    change _ = ((chunk.foldr (fun (b : Bool) n => b.toNat+2*n) 0) % 2^10).testBit i
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,digitBit]
  · have le : 1024 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow ((PositionalLookup.readDigit w).isLt.trans_le le),
        Nat.testBit_lt_two_pow ((chunkDigit chunk).isLt.trans_le le)]

private theorem onCurveOfFinite {p : Point} (h : Orchard.finiteCurvePoint p) : p.onCurve := by
  cases p with
  | identity => trivial
  | affine _ _ => exact h.2

/-- The domain start entry followed by the ordered position entries has exactly
the statement's Sinsemilla value, including a zero-extended last chunk. -/
theorem positionalHash (domain : Fin 2) (message : List Bool) {first : Fin 1024} {tail : List (Fin 1024)}
    (digits : (message.toChunks 10).map chunkDigit = first::tail) :
    let p := Orchard.parameters
    let q := if domain.val = 0 then p.qIvk else p.qNote
    positionSum p.sinsemilla ((double^[tail.length+1] q).add (double^[tail.length] (p.sinsemilla first))) tail =
      sinsemillaHash p q message := by
  dsimp only
  let q := if domain.val = 0 then Orchard.parameters.qIvk else Orchard.parameters.qNote
  have hq : q.onCurve := by
    dsimp only [q]
    split
    · exact onCurveOfFinite Orchard.fixedBasesOnCurve.2.2.2.2.1
    · exact onCurveOfFinite Orchard.fixedBasesOnCurve.2.2.2.2.2
  have h := foldDigits Orchard.parameters (fun d => onCurveOfFinite (Orchard.sinsemillaOnCurve d))
    (first::tail) q hq
  rw [← digits,List.foldl_map] at h
  change _ = (message.toChunks 10).foldl _ q
  rw [← h,digits]
  rfl

end Ironwood.R1CS.Circuit.JoinSplit.ParameterCheck
