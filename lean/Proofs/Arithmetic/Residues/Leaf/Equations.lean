import Proofs.Arithmetic.Residues.Tree

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PastaResidues

def Product.value (w : Nat → Bool) : Product → Nat
  | .none => 0
  | .square x => x.read w*x.read w
  | .mul x y => x.read w*y.read w

def linearValue (w : Nat → Bool) (xs : List (Nat × Span)) := (xs.map (fun (c,x) => c*x.read w)).sum
def Leaf.lhs (w : Nat → Bool) (row : Leaf) := row.product.value w+linearValue w row.linear
def Leaf.rhs (w : Nat → Bool) (row : Leaf) := pallas*row.quotient.read w+row.remainder.read w

private theorem signedLinear (w : Nat → Bool) (weight : Int) (xs : List (Nat × Span)) :
    rowValue w (xs.map (fun (c,x) => Monomial.linear (-weight*c) x)) = -weight*(linearValue w xs : Int) := by
  induction xs with
  | nil => simp [rowValue,linearValue]
  | cons h xs ih =>
    rcases h with ⟨c,x⟩
    change -weight*c*(x.read w : Int)+rowValue w _ = -weight*((c*x.read w+linearValue w xs : Nat) : Int)
    rw [ih]
    push_cast
    ring

theorem Leaf.rowValue_eq (row : Leaf) (w : Nat → Bool) (d : Nat) :
    rowValue w (row.monomials d) = 2^d*((row.rhs w : Int)-(row.lhs w : Int)) := by
  rcases row with ⟨product,xs,q,r⟩
  have appendRows (a b : List Monomial) : rowValue w (a++b) = rowValue w a+rowValue w b := by simp [rowValue]
  cases product <;>
    simp only [Leaf.monomials,List.nil_append,rowValue,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Monomial.value,Int.add_zero,Leaf.lhs,Leaf.rhs,Product.value,Nat.zero_add] <;>
    rw [show ((List.map (fun (c,x) => Monomial.linear (-(2^d : Int)*c) x) xs).map (Monomial.value w)).sum =
      -(2^d : Int)*(linearValue w xs : Int) from signedLinear w _ xs] <;>
    push_cast <;> ring

def modulusNat (mode : Wrap) (k : Nat) : Nat := match mode with
  | .trunc => 2^k | .cyclic => 2^k-1 | .nega => 2^k+1

private theorem modulusCast (mode : Wrap) (k : Nat) : (modulusNat mode k : Int) = (Acc.new k mode).modulus := by
  cases mode <;> simp [modulusNat,Acc.modulus,Acc.new,Nat.cast_sub (show 1≤2^k by have := Nat.two_pow_pos k;omega)]

theorem Leaf.modular {row : Leaf} {mode : Wrap} {k e p : Nat} {body : ChipBody} {next : Nat × Nat}
    (ok : row.check mode k e p body = some next) {w : Nat → Bool} (one : w 0=true) (sat : body.LocalHolds w) :
    Nat.ModEq (modulusNat mode k)
      (2^(doubled mode row)*row.lhs w) (2^(doubled mode row)*row.rhs w) := by
  have h := Leaf.sound ok one sat
  rw [row.rowValue_eq] at h
  rw [Nat.modEq_iff_dvd,modulusCast]
  push_cast
  simpa only [mul_sub] using h

theorem Leaf.low_modular {row : Leaf} {n e p : Nat} {body : ChipBody} {last : Nat × Nat}
    (ok : row.check .trunc (n+doubled .trunc row) e p body = some last) {w : Nat → Bool}
    (one : w 0=true) (sat : body.LocalHolds w) : Nat.ModEq (2^n) (row.lhs w) (row.rhs w) := by
  have h := Leaf.modular ok one sat
  simp only [modulusNat,Nat.pow_add,mul_comm (2^n)] at h
  exact Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos _).ne' h

theorem Leaf.branch_modular {row : Leaf} {j e p : Nat} {neg : Bool} {body : ChipBody} {last : Nat × Nat}
    (ok : row.check (if neg then .nega else .cyclic) j e p body = some last) {w : Nat → Bool}
    (one : w 0=true) (sat : body.LocalHolds w) : Nat.ModEq (pairModulus j neg) (row.lhs w) (row.rhs w) := by
  have h := Leaf.modular ok one sat
  cases neg <;> cases hp : row.product <;> simpa [pairModulus,modulusNat,doubled,hp] using h

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
