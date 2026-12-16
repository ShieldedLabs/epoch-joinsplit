import Proofs.Hash.Sinsemilla.Lookup
import Proofs.Curve.Parameters

/-! Check a fixed-base window lookup inside its caller's sparse matrices.
The last window consumes only the remaining three or seven scalar bits. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open PackedAdder PositionalLookup

structure Window where
  /-- Number of digit bits beyond the first two. -/
  extra : Nat
  input : Nat
  firstPin : Nat
  firstGate : Nat
  outputBits : Nat
  deriving Inhabited

def Window.width (v : Window) := v.extra + 2
def Window.leaf (v : Window) := v.firstPin + (2^v.width - 4)
def Window.products (v : Window) := 2^(v.width+1)-4
def Window.output (v : Window) := v.firstPin + v.products

private def flag (v : Window) (r i : Nat) : List Nat :=
  if r = 0 then (if i = 0 then [0,v.input+(v.extra+1)] else [v.input+(v.extra+1)])
  else [v.firstPin+(2^(r+1)-4)+i]

private def branch (v : Window) (r i : Nat) : List Nat :=
  let p := v.input+(v.extra-r)
  if i%2=0 then [0,p] else [p]

private def productGate (v : Window) (b : ChipBody) (r i : Nat) :=
  gateAt b (v.firstGate+(2^(r+2)-4)+i) (flag v r (i/2)) (branch v r i) (flag v (r+1) i)

private def resultGate (v : Window) (b : ChipBody) (table : Array Nat) (k : Nat) :=
  gateAt b (v.firstGate+v.products+k) [0]
    (selectedTerms table k v.leaf (2^v.width) ++ [v.output+k]) []

def Window.check (v : Window) (b : ChipBody) (table : Array Nat) : Bool :=
  table.size == 2^v.width &&
  (List.range (v.extra+1)).all (fun r => (List.range (2^(r+2))).all (productGate v b r)) &&
  (List.range v.outputBits).all (resultGate v b table)

def Window.digit (v : Window) (w : Nat → Bool) : Fin (2^v.width) :=
  ⟨(decode w (consecutive v.input) v.width).toNat,(decode w (consecutive v.input) v.width).isLt⟩

theorem digit_bit (v : Window) (w : Nat → Bool) {k : Nat} (hk : k<v.width) :
    w (v.input+k) = (v.digit w).val.testBit k := by
  simp [Window.digit,BitVec.testBit_toNat,decode_bit _ _ hk,consecutive,parity]

private def expected (v : Window) (w : Nat → Bool) (r i : Nat) :=
  decide (i = (v.digit w).val / 2^(v.extra+1-r))

private theorem top (v : Window) (w : Nat → Bool) (unit : w 0 = true) (i : Nat) (hi : i<2) :
    parity w (flag v 0 i) = expected v w 0 i := by
  have h := digit_bit v w (k := v.extra+1) (by unfold Window.width; omega)
  have split := bitSplit (v.digit w).val (v.extra+1)
  have bounded : (v.digit w).val < 2^(v.extra+1+1) := (v.digit w).isLt
  rw [Nat.div_eq_of_lt bounded] at split
  simp only [Nat.mul_zero,Nat.zero_add] at split
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    simp only [flag,ite_true,ite_false,Nat.reduceEqDiff,parity,Bool.xor_false,unit,h,
      expected,Nat.sub_zero,split] <;> cases (v.digit w).val.testBit (v.extra+1) <;> rfl

private theorem step (v : Window) (w : Nat → Bool) (unit : w 0 = true) {r i : Nat}
    (hr : r<v.extra+1) :
    (expected v w r (i/2) && parity w (branch v r i)) = expected v w (r+1) i := by
  have h := digit_bit v w (k := v.extra-r) (by unfold Window.width; omega)
  have split := bitSplit (v.digit w).val (v.extra-r)
  have prev : v.extra+1-r = v.extra-r+1 := by omega
  simp only [expected,prev,show v.extra+1-(r+1) = v.extra-r by omega,branch]
  by_cases even : i%2=0 <;> cases hb : (v.digit w).val.testBit (v.extra-r) <;>
    simp_all [parity] <;> omega

private theorem flags {v : Window} {b table w} (ok : v.check b table) (sat : b.LocalHolds w)
    (unit : w 0 = true) : ∀ r < v.width, ∀ i < 2^(r+1), parity w (flag v r i) = expected v w r i := by
  simp only [Window.check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  intro r
  induction r with
  | zero => intro _ i hi; exact top v w unit i hi
  | succ r ih =>
    intro hr i hi
    have h : r < v.extra+1 := by unfold Window.width at hr; omega
    have eqn := gateAt_sound (ok.1.2 r h i hi) sat
    rw [ih (by omega) (i/2) (by rw [Nat.pow_succ] at hi; omega),step v w unit h] at eqn
    exact eqn.symm

/-- Every materialized output bit belongs to the table entry indexed by the
actual little-endian scalar slice, in any satisfying local assignment. -/
theorem sound {v : Window} {b table w} (ok : v.check b table) (sat : b.LocalHolds w)
    (unit : w 0 = true) {k : Nat} (hk : k<v.outputBits) :
    w (v.output+k) = (table[(v.digit w).val]?.getD 0).testBit k := by
  have leaves : ∀ j < 2^v.width, w (v.leaf+j) = decide (j = (v.digit w).val) := by
    intro j hj
    simpa [Window.leaf,Window.width,flag,expected,parity] using
      flags ok sat unit (v.extra+1) (by unfold Window.width; omega) j hj
  have read := readSelectedTerms w table (v.digit w) k v.leaf leaves _ (Nat.le_refl _)
  simp only [Window.check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have out := gateAt_sound (ok.2 k hk) sat
  simp only [parity_append,parity,Bool.xor_false,unit,Bool.true_and,read,
    decide_eq_true (v.digit w).isLt] at out
  cases h : (table[(v.digit w).val]?.getD 0).testBit k <;> simp_all

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
