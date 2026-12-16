import Proofs.Arithmetic.Residues.Leaf.Majority
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! Checked integer identities for signed residue accumulators. Each term is a
constant, bit, product of bits, or a larger Boolean parity. Sorting terms and
checking the coefficient of every atom modulo the leaf modulus is sufficient
for every assignment, even when the larger parities share underlying pins. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder ResidueMajority

inductive Atom where
  | one
  | pin (p : Nat)
  | pair (p q : Nat)
  | affine (xs : List Nat)
  deriving Inhabited, DecidableEq, Ord

abbrev Term := Atom × Int
abbrev Poly := List Term

def boolean (b : Bool) : Int := b.toNat
def Atom.eval (w : Nat → Bool) : Atom → Int
  | .one => 1
  | .pin p => boolean (w p)
  | .pair p q => boolean (w p)*boolean (w q)
  | .affine xs => boolean (parity w xs)

def eval (w : Nat → Bool) (ts : Poly) := (ts.map (fun (a,c) => c*a.eval w)).sum

theorem append (w : Nat → Bool) (l r : Poly) : eval w (l++r) = eval w l+eval w r := by
  simp [eval]

def scan (m : Int) (a : Atom) (count : Int) : Poly → Bool
  | [] => count%m == 0
  | (b,c)::rest =>
    if a=b then scan m a (count+c) rest else count%m == 0 && scan m b c rest

private theorem scan_sound (m : Int) (w : Nat → Bool) (ts : Poly) (a : Atom) (n : Int)
    (ok : scan m a n ts) : m ∣ n*a.eval w+eval w ts := by
  induction ts generalizing a n with
  | nil =>
    simp only [scan,beq_iff_eq] at ok
    simpa [eval] using dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero ok) (a.eval w)
  | cons h ts ih =>
    obtain ⟨b,c⟩ := h
    change m ∣ n*a.eval w+(c*b.eval w+eval w ts)
    by_cases same : a=b
    · subst b
      simp [scan] at ok
      simpa [add_mul,add_assoc] using ih a _ ok
    · simp only [scan,ite_eq_right same,Bool.and_eq_true,beq_iff_eq] at ok
      exact Int.dvd_add (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero ok.1) _) (ih b _ ok.2)

def vanishes (m : Int) (ts : Poly) : Bool :=
  scan m .one 0 (ts.mergeSort (fun a b => compare a.1 b.1 != .gt))

theorem vanishes_sound {m : Int} {ts : Poly} (ok : vanishes m ts) (w : Nat → Bool) :
    m ∣ eval w ts := by
  let le := fun (a b : Term) => compare a.1 b.1 != .gt
  have perm := (List.mergeSort_perm ts le).map (fun (a,c) => c*a.eval w)
  have h := scan_sound m w (ts.mergeSort le) .one 0 ok
  simpa only [zero_mul,zero_add,eval,perm.sum_eq] using h

def cross (p q : Nat) : Atom :=
  if p=q then .pin p else if p<q then .pair p q else .pair q p

theorem cross_eval (w : Nat → Bool) (p q : Nat) : (cross p q).eval w =
    boolean (w p)*boolean (w q) := by
  unfold cross
  split
  · subst q; cases a : w p <;> simp [Atom.eval,a,boolean]
  · split <;> simp [Atom.eval,mul_comm]

def plain (c : Int) : Expr → Poly
  | [] => []
  | [p] => [(.pin p,c)]
  | [p,q] => [(.pin p,c),(.pin q,c),(cross p q,-2*c)]
  | p::q::r::xs => [(.affine (p::q::r::xs),c)]

private theorem plain_eval (w : Nat → Bool) (c : Int) (xs : Expr) :
    eval w (plain c xs) = c*boolean (parity w xs) := by
  match xs with
  | [] | [_] | _::_::_::_ => simp [plain,eval,boolean,Atom.eval,parity]
  | [p,q] =>
    change c*boolean (w p)+(c*boolean (w q)+((-2*c)*(cross p q).eval w+0)) =
      c*boolean (w p ^^ (w q ^^ false))
    rw [cross_eval]
    cases w p <;> cases w q <;> simp [boolean]
    ring

def signed (c : Int) (xs : Expr) : Poly := match canonical xs with
  | 0::rest => (.one,c) :: plain (-c) rest
  | ps => plain c ps

theorem signed_eval (w : Nat → Bool) (one : w 0=true) (c : Int) (xs : Expr) :
    eval w (signed c xs) = c*boolean (parity w xs) := by
  rw [←parity_canonical w xs]
  unfold signed
  split
  · change c*1+eval w (plain (-c) _) = _
    rw [plain_eval]
    rename_i rest hx
    rw [hx]
    simp only [parity,one,Bool.true_xor]
    cases parity w rest <;> simp [boolean]
  · exact plain_eval w c _

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
