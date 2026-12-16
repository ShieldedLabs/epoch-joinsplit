import Proofs.Arithmetic.Residues.Leaf.Terms

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PastaResidues

inductive Product where
  | none
  | square (x : Span)
  | mul (x y : Span)
  deriving Inhabited

structure Leaf where
  product : Product
  linear : List (Nat × Span)
  quotient : Span
  remainder : Span
  deriving Inhabited

private def minorSquare (acc : Acc) (x : Span) (shift : Nat) (s : Trace) : Acc × Trace := Id.run do
  let mut acc := acc
  let mut s := s
  for i in [:x.bits] do
    acc := acc.bit (Form.pin (x.pin+i)) (shift+2*i) true
    for j in [:i] do
      let pos := shift+i+j+1
      if (acc.place pos).isSome then
        acc := acc.bit (Form.pin s.pin) pos true
        let eqn := Equation.product s.gate (x.pin+i) (x.pin+j) s.pin
        s := {s with gate := s.gate+1,pin := s.pin+1,equations := s.equations.push (-(2^pos),eqn)}
  return (acc,s)

private def squareCandidate : Nat → Acc → Span → Nat → Trace → Option (Acc × Trace)
  | 0, _, _, _, _ => none
  | fuel+1, acc, x, shift, s => do
    if x.bits ≤ 8 then return minorSquare acc x shift s
    let h := x.bits/2
    let low : Span := ⟨x.pin,h⟩
    let high : Span := ⟨x.pin+h,x.bits-h⟩
    let (acc,s) ← squareCandidate fuel acc low shift s
    let (acc,s) ← squareCandidate fuel acc high (shift+2*h) s
    return (productNeg2 acc low.bus high.bus (shift+h),s)

def doubled (mode : Wrap) (leaf : Leaf) := match mode,leaf.product with
  | .trunc,.mul .. => 1
  | _,_ => 0

def Leaf.monomials (leaf : Leaf) (d : Nat) : List Monomial :=
  let weight : Int := 2^d
  let prod := match leaf.product with
    | .none => []
    | .square x => [Monomial.product (-weight) x x]
    | .mul x y => [Monomial.product (-weight) x y]
  prod ++ leaf.linear.map (fun (c,x) => Monomial.linear (-weight*c) x) ++
    [.linear (weight*pallas) leaf.quotient,.linear weight leaf.remainder]

def Leaf.startCandidate (leaf : Leaf) (mode : Wrap) (k e p : Nat) : Option (Acc × Trace) := do
  let a := Acc.new k mode
  let s : Trace := ⟨e,p,#[]⟩
  let (acc,s) ← match leaf.product with
    | .none => some (a,s)
    | .square x => squareCandidate 12 a x 0 s
    | .mul x y =>
      let half := match mode with | .trunc => 0 | .cyclic => k-1 | .nega => 2*k-1
      some (productNeg2 a x.bus y.bus half,s)
  let d := doubled mode leaf
  let acc := leaf.linear.foldl (fun a (c,x) => constTimes a x.bus c d true) acc
  let acc := (constTimes acc leaf.quotient.bus pallas d false).word leaf.remainder.bus d
  return (acc,s)

def Leaf.candidate (leaf : Leaf) (mode : Wrap) (k e p : Nat) : Option Trace := do
  let (acc,s) ← leaf.startCandidate mode k e p
  replay 128 acc s

def Leaf.check (leaf : Leaf) (mode : Wrap) (k e p : Nat) (body : ChipBody) : Option (Nat × Nat) := do
  let s ← leaf.candidate mode k e p
  guard (certifies body (Acc.new k mode).modulus (rowTerms (leaf.monomials (doubled mode leaf))) s)
  return (s.gate,s.pin)

theorem Leaf.sound {leaf : Leaf} {mode : Wrap} {k e p : Nat} {body : ChipBody} {last : Nat × Nat}
    (ok : leaf.check mode k e p body = some last) {w : Nat → Bool} (one : w 0=true)
    (sat : body.LocalHolds w) :
    (Acc.new k mode).modulus ∣ rowValue w (leaf.monomials (doubled mode leaf)) := by
  cases h : leaf.candidate mode k e p with
  | none => simp [Leaf.check,h] at ok
  | some s =>
    by_cases accepted : certifies body (Acc.new k mode).modulus (rowTerms (leaf.monomials (doubled mode leaf))) s
    · simpa [rowTerms_eval] using certifies_sound accepted one sat
    · simp [Leaf.check,h,accepted] at ok

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
