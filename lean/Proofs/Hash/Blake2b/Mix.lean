import Proofs.Arithmetic.Binary.PackedAdder
import Spec.Recovery.Blake2b

/-! Read BLAKE2b's six 64-bit adders per G from the packed matrices.
Two raw witness words per half-G store the masked sums that feed its rotations. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2
open PackedAdder RecoveryJoinSplit.Blake2b

abbrev Word := BitVec 64
def word (w : Nat → Bool) (f : PinWord) : Word := decode w f 64
def xorBus (a b : PinWord) : PinWord := fun k => a k ++ b k
def rot (a : PinWord) (shift : Nat) : PinWord := fun k => a ((k+shift)%64)

private theorem parityAppend (w : Nat → Bool) (xs ys : List Nat) :
    parity w (xs++ys) = (parity w xs ^^ parity w ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp [parity,ih]

theorem readXor (w) (a b : PinWord) : word w (xorBus a b) = word w a ^^^ word w b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [word,BitVec.getLsbD_xor,decode_bit _ _ hi,xorBus,parityAppend]

theorem readRot (w) (a : PinWord) (r : Nat) (hr : r < 64) :
    word w (rot a r) = (word w a).rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word,decode_bit _ _ hi,BitVec.getLsbD_rotateRight_of_lt hr]
  unfold rot word
  split
  · rename_i h
    rw [decode_bit _ _ (show r+i < 64 by omega)]
    rw [show (i+r)%64 = r+i by omega]
  · rw [decide_eq_true hi,Bool.true_and,decode_bit _ _ (show i-(64-r) < 64 by omega)]
    rw [show (i+r)%64 = i-(64-r) by omega]

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

def readFour (w : Nat → Bool) (q : Four PinWord) : Four Word := ⟨word w q.a,word w q.b,word w q.c,word w q.d⟩

def half (q : Four Word) (m : Word) (rd rb : Nat) : Four Word :=
  let a := q.a+q.b+m
  let d := (q.d ^^^ a).rotateRight rd
  let c := q.c+d
  ⟨a,(q.b ^^^ c).rotateRight rb,c,d⟩

/-- Intermediate words are, in physical order, a+b, d XOR new-a and b XOR new-c. -/
def halfPins (q : Four PinWord) (p rd rb : Nat) : Four PinWord :=
  ⟨xorBus (consecutive (p+64)) q.d,rot (consecutive (p+128)) rb,
   xorBus (consecutive (p+128)) q.b,rot (consecutive (p+64)) rd⟩

def checkHalf (body : ChipBody) (e p rd rb : Nat) (q : Four PinWord) (m : PinWord) : Bool :=
  let out := halfPins q p rd rb
  checkAdder 63 body e q.a q.b (consecutive p) &&
    checkAdder 63 body (e+64) (consecutive p) m out.a &&
    checkAdder 63 body (e+128) q.c out.d out.c

private theorem cancelXor (x y : Word) : x ^^^ (y ^^^ x) = y := by
  rw [BitVec.xor_comm y x,← BitVec.xor_assoc]
  simp

private theorem cancelXorRight (x y : Word) : (x ^^^ y) ^^^ x = y := by
  rw [BitVec.xor_comm (x ^^^ y) x,← BitVec.xor_assoc]
  simp

theorem half_sound {w : Nat → Bool} {body : ChipBody} (sat : body.LocalHolds w) (unit : w 0 = true)
    {e p rd rb : Nat} {q : Four PinWord} {m : PinWord} (hd : rd < 64) (hb : rb < 64)
    (ok : checkHalf body e p rd rb q m) :
    readFour w (halfPins q p rd rb) = half (readFour w q) (word w m) rd rb := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  have add {off : Nat} {x y z : PinWord} (h : checkAdder 63 body off x y z) :
      word w z = word w x + word w y := (JoinSplit.addEquations_iff (by decide) ..).mp
        (checkAdder_sound h sat unit)
  have a := add h2
  have c := add h3
  simp only [halfPins,readXor,readRot _ _ _ hd,add h1] at a c
  let newA := word w q.a + word w q.b + word w m
  have d : word w (consecutive (p+64)) = word w q.d ^^^ newA := by
    dsimp only [newA]
    rw [← a,cancelXor]
  have b : word w (consecutive (p+128)) = word w q.b ^^^ (word w q.c + (word w q.d ^^^ newA).rotateRight rd) := by
    rw [← d,← c,cancelXor]
  simp only [readFour,halfPins,half,readXor,readRot _ _ _ hd,readRot _ _ _ hb,d,b,newA,cancelXorRight]

/-- The unmasked half-G constraints admit the ordinary, deterministically computed
three intermediate words for every word input. -/
theorem half_complete (q : Four Word) (m : Word) (rd rb : Nat) :
    ∃ p rawD rawB : Word,
      JoinSplit.addEquations q.a q.b p ∧ JoinSplit.addEquations p m (rawD ^^^ q.d) ∧
      JoinSplit.addEquations q.c (rawD.rotateRight rd) (rawB ^^^ q.b) ∧
      (⟨rawD ^^^ q.d,rawB.rotateRight rb,rawB ^^^ q.b,rawD.rotateRight rd⟩ : Four Word) = half q m rd rb := by
  let a := q.a+q.b+m
  let d := q.d ^^^ a
  let c := q.c+d.rotateRight rd
  refine ⟨q.a+q.b,d,q.b ^^^ c,?_,?_,?_,?_⟩ <;>
    simp [JoinSplit.addEquations_iff (by decide : 0 < 64),a,d,c,half,cancelXorRight]

end Ironwood.R1CS.Circuit.RecoveryBlake2
