import Proofs.Arithmetic.Residues.Leaf.Binding
import Proofs.Arithmetic.Residues.Canonical

/-! One certificate for a complete signed-residue field operation. Each
branch is tied to the same full operands; the checked lcm exceeds both
integer sides and the return pins carry a checked canonical remainder. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PastaResidues

def Span.maxValue (x : Span) := 2^x.bits-1

theorem Span.read_le (x : Span) (w : Nat → Bool) : x.read w ≤ x.maxValue := by
  have h := (PackedAdder.decode w (PackedAdder.consecutive x.pin) x.bits).isLt
  change _ ≤ 2^x.bits-1
  exact Nat.le_pred_of_lt h

def ProdBound : Product → Nat
  | .none => 0 | .square x => x.maxValue*x.maxValue | .mul x y => x.maxValue*y.maxValue

def linBound (xs : List (Nat × Span)) := (xs.map (fun (c,x) => c*x.maxValue)).sum
def Leaf.maxLhs (row : Leaf) := ProdBound row.product + linBound row.linear
def Leaf.maxRhs (row : Leaf) := pallas*row.quotient.maxValue+row.remainder.maxValue

private theorem linear_le (w : Nat → Bool) (xs : List (Nat × Span)) : linearValue w xs ≤ linBound xs := by
  induction xs with
  | nil => exact le_rfl
  | cons p xs ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (p.2.read_le w)) ih

private theorem lhs_le (row : Leaf) (w : Nat → Bool) : row.lhs w ≤ row.maxLhs := by
  apply Nat.add_le_add _ (linear_le w row.linear)
  cases row.product with
  | none => exact le_rfl
  | square x => exact Nat.mul_le_mul (x.read_le w) (x.read_le w)
  | mul x y => exact Nat.mul_le_mul (x.read_le w) (y.read_le w)

def widths := pairConfig.trees.map Prod.fst
def moduli (low : Nat) := 2^low :: widths.flatMap (fun j => [pairModulus j true,pairModulus j false])
def cover (low : Nat) := (moduli low).foldl Nat.lcm 1

private theorem lcmLift {x y a : Nat} (ms : List Nat) (ha : Nat.ModEq a x y)
    (all : ∀ m ∈ ms, Nat.ModEq m x y) : Nat.ModEq (ms.foldl Nat.lcm a) x y := by
  induction ms generalizing a with
  | nil => exact ha
  | cons m ms ih => exact ih (Nat.mod_lcm ha (all _ (by simp))) (fun d hd => all d (by simp [hd]))

structure Schedule where
  low : Nat
  lowAddress : Address
  branch : Nat → Bool → Address
  tree : Nat → Span → Option Tree
  canonicalGate : Nat
  canonicalPin : Nat

def Schedule.check (s : Schedule) (body : ChipBody) (row : Leaf) :=
  (row.remainder.bits == 255 && max row.maxLhs row.maxRhs < cover s.low) &&
  ResidueCanonical.check body s.canonicalGate row.remainder.pin s.canonicalPin &&
  lowCheck body row s.low s.lowAddress &&
  widths.all (fun j => [true,false].all (fun neg =>
    branchCheck body row j neg (s.branch j neg) (s.tree j)))

theorem field_sound {s : Schedule} {body : ChipBody} {row : Leaf} (ok : s.check body row)
    {w : Nat → Bool} (one : w 0=true) (sat : body.LocalHolds w) :
    row.quotient.read w = row.lhs w / pallas ∧ row.remainder.read w = row.lhs w % pallas := by
  simp only [Schedule.check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨width,bound⟩,range⟩,low⟩,branches⟩ := ok
  have full : Nat.ModEq (cover s.low) (row.lhs w) (row.rhs w) := by
    apply lcmLift _ Nat.modEq_one
    intro m hm
    simp only [moduli,List.mem_cons,List.mem_flatMap] at hm
    rcases hm with rfl|⟨j,hj,b⟩
    · exact lowCheck_sound low one sat
    · have both := List.all_eq_true.mp branches j hj
      rcases b with rfl|rfl|b
      · exact branchCheck_sound (List.all_eq_true.mp both true (by simp)) one sat
      · exact branchCheck_sound (List.all_eq_true.mp both false (by simp)) one sat
      · contradiction
  have lhs := (lhs_le row w).trans_lt ((le_max_left ..).trans_lt bound)
  have rhs : row.rhs w < cover s.low := lt_of_le_of_lt
    (Nat.add_le_add (Nat.mul_le_mul_left pallas (row.quotient.read_le w)) (row.remainder.read_le w))
    ((le_max_right ..).trans_lt bound)
  have eqn := full.eq_of_lt_of_lt lhs rhs
  have small : row.remainder.read w < pallas := by
    change ResidueSplit.word w row.remainder.pin row.remainder.bits < pallas
    rw [width]
    exact ResidueCanonical.sound range sat one
  rw [eqn]
  simp only [Leaf.rhs,Nat.mul_add_div (by decide : 0<pallas),Nat.div_eq_of_lt small,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt small,and_self]

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
