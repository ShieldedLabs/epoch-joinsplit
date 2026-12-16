import Proofs.Arithmetic.Residues.Witness.Negacyclic
import Proofs.Arithmetic.Residues.CyclicTerminal
import Proofs.Arithmetic.Residues.Witness.Low
import Proofs.Arithmetic.Residues.Leaf.Equations

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction PastaResidues

def Leaf.earlier (l : Leaf) (pin : Nat) := l.spans.all fun x => x.pin+x.bits≤pin

private theorem sameLeaf {l : Leaf} {pin : Nat} (bound : l.earlier pin) {w z} (h : Agree pin w z) :
    l.lhs z=l.lhs w ∧ l.rhs z=l.rhs w := by
  simp only [Leaf.earlier,Leaf.spans,List.all_append,Bool.and_eq_true,List.all_cons,List.all_nil,and_true,
    decide_eq_true_eq] at bound
  obtain ⟨⟨prod,linear⟩,q,r⟩ := bound
  have same (s : Span) (le : s.pin+s.bits≤pin) : s.read z=s.read w := preserveWord h le
  have pv : l.product.value z=l.product.value w := by
    cases eqn : l.product with
    | none => rfl
    | square x => simp [eqn,Product.spans] at prod; simp [Product.value,same x prod]
    | mul x y => simp [eqn,Product.spans] at prod; simp [Product.value,same x prod.1,same y prod.2]
  have lv : linearValue z l.linear=linearValue w l.linear := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a member
    have le := List.all_eq_true.mp linear a.2 (List.mem_map.mpr ⟨a,member,rfl⟩)
    exact congrArg (a.1*·) (same a.2 (of_decide_eq_true le))
  exact ⟨congrArg₂ Nat.add pv lv,by simp only [Leaf.rhs,same _ q,same _ r]⟩

def Leaf.goal (l : Leaf) (mode : Wrap) := rowTerms (l.monomials (doubled mode l))

def AccumulatorTerminal.checkedFor (s : AccumulatorTerminal) (mode : Wrap) (b : ChipBody)
    (k e pin : Nat) (goal : Poly) := match mode with
  | .trunc => s.lowCheck b k e pin goal
  | .cyclic => s.cyclicCheck b k e pin goal
  | .nega => s.negaCheck b k e pin goal

def Leaf.construction (l : Leaf) (mode : Wrap) (b : ChipBody) (k e pin : Nat) :
    Option {s : AccumulatorTerminal // l.earlier pin ∧ s.checkedFor mode b k e pin (l.goal mode)} := do
  let (acc,cursor) ← l.startCandidate mode k e pin
  let s ← compressTerminal 128 acc cursor
  if h : l.earlier pin ∧ s.checkedFor mode b k e pin (l.goal mode) then return ⟨s,h⟩ else none

def AccumulatorTerminal.endGate (s : AccumulatorTerminal) (mode : Wrap) (k : Nat) := match mode with
  | .trunc => s.trace.gate+s.lowCost+(k-1)
  | .cyclic => s.trace.gate+s.flagCost+k
  | .nega => s.trace.gate+k

def AccumulatorTerminal.endPin (s : AccumulatorTerminal) (mode : Wrap) := match mode with
  | .cyclic => s.trace.pin+s.flagCost
  | _ => s.trace.pin

/-- Construct every physical leaf gate from the modular field identity on
the leaf's actual operands, including its optional one-bit product shift. -/
theorem Leaf.complete {l : Leaf} {s : AccumulatorTerminal} {mode : Wrap} {b : ChipBody} {k e pin}
    (checked : l.earlier pin ∧ s.checkedFor mode b k e pin (l.goal mode)) (w : Nat → Bool) (one : w 0=true)
    (honest : Nat.ModEq (modulusNat mode k) (2^(doubled mode l)*l.lhs w) (2^(doubled mode l)*l.rhs w)) :
    ∃ v, Agree pin w v ∧ ∀ z, Agree (s.endPin mode) v z → ∀ i<s.endGate mode k-e, HoldsAt b z (e+i) := by
  have identity (z : Nat → Bool) (ext : Agree pin w z) : ((modulusNat mode k : Nat) : Int) ∣ eval z (l.goal mode) := by
    obtain ⟨lhs,rhs⟩ := sameLeaf checked.1 ext
    rw [Leaf.goal,rowTerms_eval,l.rowValue_eq,rhs,lhs]
    have rel := Nat.modEq_iff_dvd.mp honest
    push_cast at rel
    rwa [mul_sub]
  cases mode with
  | nega => exact s.completeNega checked.2 w one identity
  | cyclic => exact s.completeCyclic checked.2 w one identity
  | trunc => exact s.completeLow checked.2 w one identity

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
