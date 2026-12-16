import Proofs.Arithmetic.Residues.Identity
import Proofs.Arithmetic.Residues.Leaf.Carry

/-! Gate identities used by the integer congruence checker. A dropped carry is
permitted only when its weighted contribution is divisible by the modulus. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder ResidueMajority

inductive Equation where
  | majority (gate pin : Nat) (a b c : Expr)
  | dropCarry (a b c : Expr)
  | ripple (gate : Nat) (a b result next : Expr)
  | zero (gate : Nat) (a : Expr)
  | product (gate p q out : Nat)
  deriving Inhabited

def sumBit (a b c : Expr) := xor a (xor b c)

def Equation.check (m c : Int) (body : ChipBody) : Equation → Bool
  | .majority e p a b d => (node p a b d).check body e
  | .dropCarry .. => (2*c)%m == 0
  | .ripple e a b r next => gateAt body e (a++b) (b++r) (a++next)
  | .zero e a => a.isEmpty || gateAt body e [0] a []
  | .product e p q out => gateAt body e [p] [q] [out]

def adderTerms (c : Int) (a b d r : Expr) : Poly :=
  signed c a ++ signed c b ++ signed c d ++ signed (-c) r

def Equation.terms (c : Int) : Equation → Poly
  | .majority _ p a b d =>
    adderTerms c a b d (sumBit a b d) ++ signed (-2*c) (node p a b d).out
  | .dropCarry a b d => adderTerms c a b d (sumBit a b d)
  | .ripple _ a b r next =>
    adderTerms c a b (sumBit a b r) r ++ signed (-2*c) next
  | .zero _ a => signed c a
  | .product _ p q out => [(cross p q,c),(.pin out,-c)]

private theorem adderEval (w : Nat → Bool) (one : w 0 = true) (c : Int) (a b d r : Expr) :
    eval w (adderTerms c a b d r) =
    c*(boolean (parity w a)+boolean (parity w b)+boolean (parity w d)-boolean (parity w r)) := by
  simp only [adderTerms,append,signed_eval w one]
  ring

private theorem weightedBit (a b c : Bool) :
    boolean a+boolean b+boolean c-boolean (a ^^ (b ^^ c)) = 2*boolean (Bool.atLeastTwo a b c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem rippleBit (a b r next : Bool)
    (h : ((a ^^ b) && (b ^^ r))=(a ^^ next)) :
    boolean a+boolean b+boolean (a ^^ (b ^^ r))-boolean r=2*boolean next := by
  cases a <;> cases b <;> cases r <;> cases next <;> trivial

def Equation.gate : Equation → Option Nat
  | .majority e .. | .ripple e .. | .zero e .. | .product e .. => some e
  | .dropCarry .. => none

theorem Equation.soundUsing {m c : Int} {body : ChipBody} (eqn : Equation) (ok : eqn.check m c body)
    {w : Nat → Bool} (one : w 0 = true) (holds : ∀ e a b d, eqn.gate = some e → gateAt body e a b d →
      (parity w a && parity w b)=parity w d) : m ∣ eval w (eqn.terms c) := by
  cases eqn with
  | majority e p a b d =>
    let n := node p a b d
    have accepted : n.accept w := by
      change n.check body e = true at ok
      rcases h : n with ⟨out,_|⟨u,v,z⟩⟩ <;> rw [h] at ok
      · trivial
      · exact holds _ _ _ _ rfl ok
    have majority := (node_iff p a b d w one).mp accepted
    simp only [Equation.terms,append,adderEval w one,signed_eval w one,sumBit,eval_xor,weightedBit,majority]
    convert dvd_zero m using 1; ring
  | dropCarry a b d =>
    simp only [Equation.terms,adderEval w one,sumBit,eval_xor,weightedBit]
    rw [←mul_assoc,mul_comm c 2]
    exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (beq_iff_eq.mp ok)) _
  | ripple e a b r next =>
    have gate := holds _ _ _ _ rfl ok
    simp only [parity_append] at gate
    simp only [Equation.terms,append,adderEval w one,signed_eval w one,sumBit,eval_xor,rippleBit _ _ _ _ gate]
    convert dvd_zero m using 1; ring
  | zero e a =>
    simp only [Equation.terms,signed_eval w one,Equation.check,Bool.or_eq_true] at *
    rcases ok with h|h
    · simp [List.isEmpty_iff.mp h,parity,boolean]
    · have gate := holds _ _ _ _ rfl h
      simp only [parity,one,Bool.xor_false,Bool.true_and] at gate
      simp [gate,boolean]
  | product e p q out =>
    have gate := holds _ _ _ _ rfl ok
    simp only [parity,Bool.xor_false] at gate
    change m ∣ c*(cross p q).eval w+(-c*boolean (w out)+0)
    rw [cross_eval,←gate]
    cases w p <;> cases w q <;> simp [boolean]

theorem Equation.sound {m c : Int} {body : ChipBody} (eqn : Equation) (ok : eqn.check m c body)
    {w : Nat → Bool} (one : w 0 = true) (sat : body.LocalHolds w) : m ∣ eval w (eqn.terms c) :=
  eqn.soundUsing ok one (fun _ _ _ _ _ checked => gateAt_sound checked sat)

abbrev Step := Int × Equation

def gateTerms (xs : List Step) : Poly := xs.flatMap fun (c,e) => e.terms c

theorem gateTerms_sound {m : Int} {body : ChipBody} (xs : List Step)
    (ok : xs.all (fun (c,e) => e.check m c body)) {w : Nat → Bool} (one : w 0 = true)
    (sat : body.LocalHolds w) : m ∣ eval w (gateTerms xs) := by
  induction xs with
  | nil => simp [gateTerms,eval]
  | cons h xs ih =>
    rcases h with ⟨c,e⟩
    simp only [List.all_cons,Bool.and_eq_true] at ok
    change m ∣ eval w (e.terms c ++ gateTerms xs)
    rw [append]
    exact Int.dvd_add (e.sound ok.1 one sat) (ih ok.2)

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
