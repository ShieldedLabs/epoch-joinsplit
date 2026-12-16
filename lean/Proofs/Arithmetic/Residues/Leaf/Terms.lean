import Proofs.Arithmetic.Residues.NegaSplit

/-! Word-level polynomials used as the independent targets of the residue
leaf checker. The coefficients describe the mathematical product or field
matrix row. They are independent of signed-digit multiplier decomposition. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity

structure Span where
  pin : Nat
  bits : Nat
  deriving Inhabited, DecidableEq

def Span.bus (s : Span) := rawBus s.pin s.bits

def Span.read (s : Span) (w : Nat → Bool) := ResidueSplit.word w s.pin s.bits

private def pinTimesWord (c : Int) (p q : Nat) : Nat → Poly
  | 0 => []
  | n+1 => (cross p (q+n),c*2^n) :: pinTimesWord c p q n

private theorem pinTimesWord_eval (c : Int) (w : Nat → Bool) (p q n : Nat) :
    eval w (pinTimesWord c p q n) = c*boolean (w p)*(ResidueSplit.word w q n : Int) := by
  simp only [ResidueSplit.word,←ResidueCompress.weighted_decode]
  induction n with
  | zero => simp [pinTimesWord,ResidueCompress.weighted,eval]
  | succ n ih =>
    change c*2^n*(cross p (q+n)).eval w+eval w (pinTimesWord c p q n) = _
    rw [ih,cross_eval]
    simp only [ResidueCompress.weighted,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      PackedAdder.consecutive,PackedAdder.parity,Bool.xor_false,boolean]
    ring

private def wordProduct (c : Int) (p : Nat) (y : Span) : Nat → Poly
  | 0 => []
  | n+1 => pinTimesWord (c*2^n) (p+n) y.pin y.bits ++ wordProduct c p y n

private theorem wordProduct_eval (c : Int) (w : Nat → Bool) (p : Nat) (y : Span) (n : Nat) :
    eval w (wordProduct c p y n) = c*(ResidueSplit.word w p n : Int)*(y.read w : Int) := by
  simp only [ResidueSplit.word,←ResidueCompress.weighted_decode]
  induction n with
  | zero => simp [wordProduct,ResidueCompress.weighted,eval]
  | succ n ih =>
    rw [wordProduct,append,ih,pinTimesWord_eval]
    simp only [ResidueCompress.weighted,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      PackedAdder.consecutive,PackedAdder.parity,Bool.xor_false,Span.read,boolean]
    ring

inductive Monomial where
  | linear (c : Int) (x : Span)
  | product (c : Int) (x y : Span)
  deriving Inhabited

def Monomial.terms : Monomial → Poly
  | .linear c x => rawTerms c x.pin x.bits
  | .product c x y => wordProduct c x.pin y x.bits

def Monomial.value (w : Nat → Bool) : Monomial → Int
  | .linear c x => c*(x.read w : Int)
  | .product c x y => c*(x.read w : Int)*(y.read w : Int)

theorem Monomial.eval_terms (w : Nat → Bool) (a : Monomial) :
    eval w a.terms = a.value w := by
  cases a with
  | linear c x => exact rawTerms_eval ..
  | product c x y => exact wordProduct_eval ..

def rowTerms (xs : List Monomial) := xs.flatMap Monomial.terms
def rowValue (w : Nat → Bool) (xs : List Monomial) := (xs.map (Monomial.value w)).sum

theorem rowTerms_eval (xs : List Monomial) (w : Nat → Bool) : eval w (rowTerms xs) = rowValue w xs := by
  induction xs with
  | nil => simp [rowTerms,rowValue,eval]
  | cons x xs ih =>
    change eval w (x.terms++rowTerms xs) = x.value w + rowValue w xs
    rw [append,ih,x.eval_terms]
end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
