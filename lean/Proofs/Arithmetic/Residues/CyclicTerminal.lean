import Proofs.Arithmetic.Residues.Witness.Cyclic
import Proofs.Arithmetic.Residues.TerminalPrefix

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction ResidueMajority

def AccumulatorTerminal.flagNode (s : AccumulatorTerminal) :=
  product s.trace.pin (inv (s.left 0)) (inv (s.right 0))
def AccumulatorTerminal.flagCost (s : AccumulatorTerminal) := if s.target=0 then s.flagNode.cost else 0
def AccumulatorTerminal.cyclicWord (s : AccumulatorTerminal) : PinWord :=
  if s.target=0 then fun _ => inv s.flagNode.out else literal s.target

def AccumulatorTerminal.cyclicCheck (s : AccumulatorTerminal) (b : ChipBody) (k e p : Nat) (goal : Poly) :=
  0<k && s.target<2^k-1 && s.prefixCheck b (2^k-1) k e p goal &&
  Forward.check b s.trace.gate s.trace.pin s.flagCost &&
  (s.target != 0 || s.flagNode.check b s.trace.gate) &&
  ResidueCarry.checked b (s.trace.gate+s.flagCost) k false s.left s.right s.cyclicWord

private theorem repeatedDecode (w : Nat → Bool) (f : List Nat) (k : Nat) :
    decode w (fun _ => f) k=(if parity w f then BitVec.allOnes k else 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [decode_bit _ _ hi]
  cases h : parity w f <;> simp [hi]

private theorem cyclicOutput {s : AccumulatorTerminal} {k : Nat} (positive : 0<k) (z : Nat → Bool) (unit : z 0=true)
    (choice : s.target=0 → s.flagNode.accept z) :
    decode z s.cyclicWord k=ResidueCarry.cyclicResult (decode z s.left k) (decode z s.right k) s.target := by
  by_cases zero : s.target=0
  · have boolean := (product_iff s.trace.pin _ _ z unit).mp (choice zero)
    change parity z s.flagNode.out=(_ && _) at boolean
    rw [eval_inv z unit,eval_inv z unit] at boolean
    rw [AccumulatorTerminal.cyclicWord,ite_eq_left zero,repeatedDecode,eval_inv z unit,boolean]
    simp only [ResidueCarry.cyclicResult,zero,↓reduceIte,decode_bit _ _ positive]
    cases parity z (s.left 0) <;> cases parity z (s.right 0) <;> rfl
  · simp [AccumulatorTerminal.cyclicWord,ResidueCarry.cyclicResult,zero,decodeLiteral unit]

/-- The deployed cyclic accumulator admits satisfying packed witnesses for
every modularly valid set of input words, including either zero representation. -/
theorem AccumulatorTerminal.completeCyclic {b : ChipBody} {s : AccumulatorTerminal} {k e pin goal}
    (ok : s.cyclicCheck b k e pin goal) (w : Nat → Bool) (one : w 0=true)
    (input : ∀ z, Agree pin w z → ((2^k-1 : Nat) : Int) ∣ eval z goal) :
    ∃ v, Agree pin w v ∧ ∀ z, Agree (s.trace.pin+s.flagCost) v z →
      ∀ i<s.trace.gate+s.flagCost+k-e, HoldsAt b z (e+i) := by
  simp only [AccumulatorTerminal.cyclicCheck,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at ok
  obtain ⟨hk,range,firstGates,forward,flag,carry⟩ := ok
  obtain ⟨pos,base,atPin⟩ := AccumulatorTerminal.prefixBounds firstGates
  obtain ⟨u,ku,before⟩ := s.prefixComplete firstGates w one input
  obtain ⟨v,kv,scratch⟩ := Forward.complete forward u
  have preserve := agree_trans ku (agree_lower kv (by omega : pin≤s.trace.pin))
  refine ⟨v,preserve,fun z ext i hi => ?_⟩
  have old := agree_trans kv (agree_lower ext (by omega))
  obtain ⟨early,modular⟩ := before z old
  have unit := ((ku 0 pos).trans (old 0 (by omega))).symm.trans one
  by_cases prev : i<s.trace.gate-e
  · exact early i prev
  by_cases prep : e+i<s.trace.gate+s.flagCost
  · rw [show e+i=s.trace.gate+(e+i-s.trace.gate) by omega]
    exact scratch z ext _ (by omega)
  have out := cyclicOutput hk z unit (s := s) (by
    intro zero
    have node : s.flagNode.check b s.trace.gate := by simpa only [zero,bne_self_eq_false,Bool.false_or] using flag
    exact (s.flagNode.holds_iff node z).mp (fun j hj => scratch z ext j (by simpa only [AccumulatorTerminal.flagCost,zero,↓reduceIte] using hj)))
  have total := ResidueCarry.cyclicTotal hk range modular
  rw [←out] at total
  rw [show e+i=s.trace.gate+s.flagCost+(e+i-(s.trace.gate+s.flagCost)) by omega]
  exact (ResidueCarry.packed_iff carry hk z unit).mpr total _ (by omega)

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
