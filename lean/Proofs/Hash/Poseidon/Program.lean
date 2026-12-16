import Proofs.Hash.Poseidon.Add
import Proofs.Hash.Poseidon.Ports

/-! Straight-line field operations for the ordinary Poseidon round frames.
Register identifiers are slots in program order. The separate physical cursor
records the actual local pins, packed adder gates and child invocation order. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix PackedAdder

inductive Op where
  | add (a b : Nat)
  | square (a : Nat)
  | mul (a b : Nat)
  | scale (coefficient : F) (a : Nat)
  | linear (m : M) (a b c : Nat)
  deriving Inhabited

def Op.arity : Op → Nat
  | .linear .. => 3 | _ => 1

def Op.eval (regs : Array F) : Op → Array F
  | .add a b => #[regs[a]! + regs[b]!]
  | .square a => #[regs[a]! * regs[a]!]
  | .mul a b => #[regs[a]! * regs[b]!]
  | .scale c a => #[c * regs[a]!]
  | .linear m a b c => Array.ofFn fun j => (m *ᵥ ![regs[a]!,regs[b]!,regs[c]!]) j

def run (ops : List Op) (v : Array F) := ops.foldl (fun rs o => rs ++ o.eval rs) v

structure Program where
  inputs : Nat
  ops : List Op
  result : Fin 3 → Nat

def Program.eval (p : Program) (xs : Array F) : V :=
  let regs := run p.ops xs
  fun i => regs[p.result i]!

/-- Inputs 0,1,2 are the state and 3,4,5 are round constants. The full S-box
at register i first squares twice and then multiplies by the original lane. -/
def fullSBoxes : List Op :=
  [.add 0 3,.square 6,.square 7,.mul 6 8,
   .add 1 4,.square 10,.square 11,.mul 10 12,
   .add 2 5,.square 14,.square 15,.mul 14 16]

def rowOps (m : M) (row : Fin 3) (first : Nat) : List Op :=
  [.scale (m row 0) 9,.scale (m row 1) 13,.scale (m row 2) 17,.add (first+1) (first+2),.add first (first+3)]

def full (m : M) (tuned : Bool) : Program :=
  if tuned then ⟨6,fullSBoxes ++ [.linear m 9 13 17],![18,19,20]⟩
  else ⟨6,fullSBoxes ++ rowOps m 0 18 ++ rowOps m 1 23 ++ rowOps m 2 28,![22,27,32]⟩

/-- Sparse frame inputs 6,7,8,9 hold the two nonconstant top coefficients
and the two first-column coefficients for the lower lanes. -/
def sparseRound (m00 : F) : Program := ⟨10,
  [.add 0 3,.square 10,.square 11,.mul 10 12,.add 1 4,.add 2 5,
   .scale m00 13,.mul 6 14,.mul 7 15,.add 17 18,.add 16 19,
   .mul 8 13,.add 14 21,.mul 9 13,.add 15 23],![20,22,24]⟩

def arguments (v c : V) : Array F := #[v 0,v 1,v 2,c 0,c 1,c 2]

theorem full_eval (m : M) (tuned : Bool) (v c : V) :
    (full m tuned).eval (arguments v c) = m *ᵥ sbox true (v+c) := by
  cases tuned <;> funext i <;> fin_cases i <;>
    simp [Program.eval,full,run,fullSBoxes,rowOps,Op.eval,arguments,sbox,Matrix.mulVec,
      dotProduct,Fin.sum_univ_three,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one] <;> ring

theorem sparse_eval (m a b d e : F) (v c : V) :
    (sparseRound m).eval (arguments v c ++ #[a,b,d,e]) =
      !![m,a,b;d,1,0;e,0,1] *ᵥ sbox false (v+c) := by
  funext i
  fin_cases i <;> simp [Program.eval,sparseRound,run,Op.eval,arguments,sbox,Matrix.mulVec,
    dotProduct,Fin.sum_univ_three,Pi.add_apply] <;> ring

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
