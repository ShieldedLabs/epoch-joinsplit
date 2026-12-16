import Proofs.Arithmetic.Residues.Leaf.Majority
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! A carry-save compressor replaces three arbitrary affine words by their
parity sum and the one-bit cyclic rotation of the majority word. Its modular
identity follows from the physical gate used at each non-affine bit. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueCompress
open PackedAdder ResidueMajority

def weighted : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => weighted n f + 2^n*f n

theorem weighted_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    weighted n f = weighted n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [weighted,weighted,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem weighted_bits (n : Nat) (f : Nat → Bool) :
    weighted n (fun i => (f i).toNat) < 2^n ∧
      ∀ i < n, (weighted n (fun j => (f j).toNat)).testBit i = f i := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    obtain ⟨low,read⟩ := ih
    constructor
    · simp only [weighted,Nat.pow_succ]
      cases f n <;> simp <;> omega
    · intro i hi
      rw [weighted,Nat.add_comm,Nat.testBit_two_pow_mul_add _ low]
      by_cases small : i < n
      · simpa [small] using read i small
      · have : i=n := by omega
        subst i
        cases f n <;> simp

theorem weighted_decode (w : Nat → Bool) (x : PinWord) (k : Nat) :
    weighted k (fun i => (parity w (x i)).toNat) = (decode w x k).toNat := by
  obtain ⟨bound,bits⟩ := weighted_bits k (fun i => parity w (x i))
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · rw [bits i hi,BitVec.testBit_toNat,decode_bit _ _ hi]
  · rw [Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        BitVec.testBit_toNat,BitVec.getLsbD_of_ge _ _ (by omega)]

theorem weightedFullAdder (n : Nat) (a b c s d : Nat → Bool)
    (bit : ∀ i < n, (a i).toNat+(b i).toNat+(c i).toNat=(s i).toNat+2*(d i).toNat) :
    weighted n (fun i => (a i).toNat)+weighted n (fun i => (b i).toNat)+
      weighted n (fun i => (c i).toNat) =
    weighted n (fun i => (s i).toNat)+2*weighted n (fun i => (d i).toNat) := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    have prior := ih (fun i hi => bit i (by omega))
    have endBit := congrArg (2^n*·) (bit n (by omega))
    simp only [weighted,Nat.mul_add,Nat.mul_left_comm (2^n) 2] at *
    omega

private theorem rotateWeight (n b : Nat) (f : Nat → Nat) :
    weighted (n+1) (fun i => if i = 0 then b else f (i-1)) = b+2*weighted n f := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    rw [weighted,ih]
    simp only [weighted]
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel_right,Nat.pow_succ]
    ring

abbrev Word := Array Expr
def bit (x : Word) (i : Nat) : Expr := x[i]?.getD []
def read (w : Nat → Bool) (x : Word) (k : Nat) := (decode w (bit x) k).toNat

structure Plan where
  offsets : Array Nat
  cost : Nat

def plan (p k : Nat) (x y z : Word) : Plan := Id.run do
  let mut a := #[]
  let mut count := 0
  for i in [:k] do
    a := a.push count
    count := count+(node (p+count) (bit x i) (bit y i) (bit z i)).cost
  return ⟨a,count⟩

def atLane (t : Plan) (p : Nat) (x y z : Word) (i : Nat) : Node :=
  node (p+t.offsets[i]?.getD 0) (bit x i) (bit y i) (bit z i)

def sum (k : Nat) (x y z : Word) : Word := Array.ofFn fun i : Fin k =>
  xor (xor (bit x i) (bit y i)) (bit z i)

def rotated (t : Plan) (p k : Nat) (x y z : Word) : Word := Array.ofFn fun i : Fin k =>
  (atLane t p x y z (if i.val = 0 then k-1 else i.val-1)).out

def check (t : Plan) (body : ChipBody) (e p k : Nat) (x y z : Word) :=
  (List.range k).all fun i => (atLane t p x y z i).check body (e+t.offsets[i]?.getD 0)

private theorem accepted (n : Node) {body : ChipBody} {e : Nat} (h : n.check body e) {w}
    (sat : body.LocalHolds w) : n.accept w := by
  rcases n with ⟨out,_|⟨a,b,c⟩⟩
  · trivial
  · exact gateAt_sound h sat

theorem soundOfLanes {t : Plan} {p k : Nat} {x y z : Word} (hk : 0<k)
    {w : Nat → Bool} (one : w 0=true)
    (lanes : ∀ i<k, (atLane t p x y z i).accept w) :
    Nat.ModEq (2^k-1) (read w x k+read w y k+read w z k)
      (read w (sum k x y z) k+read w (rotated t p k x y z) k) := by
  let carry := fun i => parity w (atLane t p x y z i).out
  have localBit (i : Nat) (hi : i < k) : carry i =
      Bool.atLeastTwo (parity w (bit x i)) (parity w (bit y i)) (parity w (bit z i)) :=
    (node_iff _ _ _ _ _ one).mp (lanes i hi)
  have weights := weightedFullAdder k (fun i => parity w (bit x i)) (fun i => parity w (bit y i))
    (fun i => parity w (bit z i)) (fun i => parity w (bit (sum k x y z) i)) carry (by
      intro i hi
      simp only [bit,sum,Array.getElem?_ofFn,hi,↓reduceDIte,Option.getD_some,eval_xor,localBit i hi,
        Bool.xor_assoc]
      exact fullAdder ..)
  simp only [weighted_decode] at weights
  have rot := weighted_decode w (bit (rotated t p k x y z)) k
  have rotatedVal : weighted k (fun i => (parity w (bit (rotated t p k x y z) i)).toNat) =
      weighted k (fun i => if i=0 then (carry (k-1)).toNat else (carry (i-1)).toNat) := by
    apply weighted_congr
    intro i hi
    simp only [bit,rotated,Array.getElem?_ofFn,hi,↓reduceDIte,Option.getD_some]
    split <;> rfl
  rw [rotatedVal] at rot
  cases k with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel_right] at rot
    change Nat.ModEq _ _ _
    unfold read
    rw [weights,←rot]
    rw [rotateWeight n (carry n).toNat (fun i => (carry i).toNat)]
    simp only [weighted,Nat.pow_succ]
    have pos := Nat.two_pow_pos n
    generalize 2^n = B at *

    generalize (carry n).toNat = d at *
    apply Nat.ModEq.add_left
    have delta : 2*(weighted n (fun i => (carry i).toNat)+B*d) =
        (d+2*weighted n (fun i => (carry i).toNat))+(2*B-1)*d := by
      have h := congrArg (·*d) (show 2*B-1+1 = 2*B by omega)
      simp only [Nat.add_mul,Nat.one_mul] at h
      rw [Nat.mul_add,←Nat.mul_assoc,←h]
      omega
    rw [delta,Nat.mul_comm B 2]
    exact (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
theorem sound {t : Plan} {body : ChipBody} {e p k : Nat} {x y z : Word}
    (ok : check t body e p k x y z) (hk : 0 < k) {w : Nat → Bool} (one : w 0 = true)
    (sat : body.LocalHolds w) :
    Nat.ModEq (2^k-1) (read w x k+read w y k+read w z k)
      (read w (sum k x y z) k+read w (rotated t p k x y z) k) := by
  exact soundOfLanes hk one (fun i hi => accepted _ (List.all_eq_true.mp ok i (List.mem_range.mpr hi)) sat)

end Ironwood.R1CS.Circuit.JoinSplit.ResidueCompress
