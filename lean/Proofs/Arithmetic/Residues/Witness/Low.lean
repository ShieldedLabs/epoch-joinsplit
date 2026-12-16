import Proofs.Arithmetic.Residues.TerminalPrefix

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction

private def carryForm (s : AccumulatorTerminal) (i : Nat) :=
  s.left i ++ s.right i ++ literal s.target i

def AccumulatorTerminal.lowCost (s : AccumulatorTerminal) := (!(canonical (carryForm s 0)).isEmpty).toNat

def AccumulatorTerminal.lowGates (s : AccumulatorTerminal) (b : ChipBody) (k : Nat) :=
  (s.lowCost==0 || gateAt b s.trace.gate [0] (carryForm s 0) []) &&
  (List.range (k-1)).all fun i =>
    gateAt b (s.trace.gate+s.lowCost+i) (s.left i ++ s.right i) (s.right i ++ literal s.target i)
      (s.left i ++ carryForm s (i+1))

def AccumulatorTerminal.lowCheck (s : AccumulatorTerminal) (b : ChipBody) (k e pin : Nat) (goal : Poly) :=
  0<k && s.prefixCheck b (2^k) k e pin goal && s.lowGates b k

theorem AccumulatorTerminal.completeLow {b : ChipBody} {s : AccumulatorTerminal} {k e pin goal}
    (ok : s.lowCheck b k e pin goal) (w : Nat → Bool) (one : w 0=true)
    (input : ∀ z, Agree pin w z → ((2^k : Nat) : Int) ∣ eval z goal) :
    ∃ v, Agree pin w v ∧ ∀ z, Agree s.trace.pin v z →
      ∀ i<s.trace.gate+s.lowCost+(k-1)-e, HoldsAt b z (e+i) := by
  simp only [AccumulatorTerminal.lowCheck,AccumulatorTerminal.lowGates,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at ok
  obtain ⟨hk,firstGates,low,more⟩ := ok
  obtain ⟨pos,base,atPin⟩ := AccumulatorTerminal.prefixBounds firstGates
  obtain ⟨v,kv,early⟩ := s.prefixComplete firstGates w one input
  refine ⟨v,kv,fun z ext i hi => ?_⟩
  obtain ⟨prior,modular⟩ := early z ext
  have unit := ((kv 0 pos).trans (ext 0 (by omega))).symm.trans one
  by_cases prev : i<s.trace.gate-e
  · exact prior i prev
  have eqn : decode z (literal s.target) k=decode z s.left k+decode z s.right k := by
    apply BitVec.eq_of_toNat_eq
    rw [decodeLiteral unit,BitVec.toNat_ofNat,BitVec.toNat_add]
    exact modular
  have adds := (addEquations_iff hk ..).mpr eqn
  by_cases atLow : e+i<s.trace.gate+s.lowCost
  · have cost : s.lowCost=1 := by
      change ((!_).toNat)=1
      cases h : (canonical (carryForm s 0)).isEmpty <;>
        simp only [AccumulatorTerminal.lowCost,h,Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] at atLow ⊢
      omega
    have gate := (Bool.or_eq_true_iff.mp low).resolve_left (by simp [cost])
    rw [show e+i=s.trace.gate by omega]
    apply (gateAt_iff gate z).mpr
    simpa only [carryForm,parity,unit,Bool.xor_false,Bool.true_and,parity_append,decode_bit _ _ hk,Bool.xor_assoc] using adds.1
  · let j := e+i-(s.trace.gate+s.lowCost)
    have hj : j+1<k := by dsimp [j];omega
    have h := adds.2 j hj
    rw [show e+i=s.trace.gate+s.lowCost+j by dsimp [j];omega]
    apply (gateAt_iff (List.all_eq_true.mp more j (List.mem_range.mpr (by omega))) z).mpr
    simpa only [carryForm,parity_append,decode_bit _ _ (by omega : j<k),decode_bit _ _ hj,Bool.xor_assoc] using h

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
