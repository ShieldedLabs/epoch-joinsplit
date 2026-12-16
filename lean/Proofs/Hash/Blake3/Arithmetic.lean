import Spec.Blake3
import Init.Data.BitVec.Bitblast
import Lean

/-! The Boolean carry products of the scalar BLAKE3 chip represented by 32-bit
words. Left shift drops the carry out of bit 31 and fixes the incoming carry at
bit 0 to zero. -/
namespace HashBased.BLAKE3

/-- Bit zero supplies the linear low-bit equation. Bit `i+1` says
`(xᵢ xor yᵢ) and (yᵢ xor sᵢ) = xᵢ xor (xᵢ₊₁ xor yᵢ₊₁ xor sᵢ₊₁)`. -/
def AddEq (x y s : Word) : Prop :=
  ((((x ^^^ y) &&& (y ^^^ s)) ^^^ x) <<< (1 : Nat)) = x ^^^ y ^^^ s

/-- One linear low-bit equation and the 31 scalar A·B=C equations. -/
def AddLanes (x y s : Word) : Prop :=
  (x.getLsbD 0 ^^ y.getLsbD 0) = s.getLsbD 0 ∧ ∀ i : Nat, i < 31 →
    ((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ s.getLsbD i)) =
      (x.getLsbD i ^^ (x.getLsbD (i+1) ^^ y.getLsbD (i+1) ^^ s.getLsbD (i+1)))

private theorem low_iff (x y s : Bool) : (false = (x ^^ y ^^ s)) ↔ (x ^^ y) = s := by
  decide +revert
private theorem next_iff (p x n : Bool) : ((p ^^ x) = n) ↔ p = (x ^^ n) := by decide +revert

theorem lanes_iff (x y s : Word) : AddLanes x y s ↔ AddEq x y s := by
  unfold AddLanes AddEq
  rw [BitVec.eq_of_getLsbD_eq_iff]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  constructor
  · rintro ⟨lo, rest⟩ i hi
    cases i with
    | zero => simpa only [show decide (0 < 32) = true from rfl, show decide (0 < 1) = true from rfl, Bool.not_true, Bool.and_false, Bool.false_and] using (low_iff _ _ _).mpr lo
    | succ i =>
      have hsmall : i < 31 := by omega
      simpa only [decide_eq_true hi, decide_eq_true hsmall, Nat.not_lt_zero, Nat.add_one_sub_one,
        Nat.succ_sub_one, Nat.succ_lt_succ_iff, decide_false, Bool.not_false, Bool.true_and]
        using (next_iff _ _ _).mpr (rest i (by omega))
  · intro h
    constructor
    · exact (low_iff _ _ _).mp (by simpa only [show decide (0 < 32) = true from rfl, show decide (0 < 1) = true from rfl, Bool.not_true, Bool.and_false, Bool.false_and] using h 0 (by decide))
    · intro i hi
      have hi' : i+1 < 32 := by omega
      apply (next_iff _ _ _).mp
      simpa only [decide_eq_true hi, decide_eq_true hi', Nat.not_lt_zero, Nat.add_one_sub_one,
        Nat.succ_sub_one, Nat.succ_lt_succ_iff, decide_false, Bool.not_false, Bool.true_and]
        using h (i+1) hi'

private theorem bit_sum (x y s c : Bool) :
    (s = (x ^^ (y ^^ c))) ↔ (x ^^ y ^^ s) = c := by decide +revert

private theorem bit_carry (x y s n : Bool) :
    (((x ^^ y) && (y ^^ s)) = (x ^^ n)) ↔ n = Bool.atLeastTwo x y (x ^^ y ^^ s) := by
  decide +revert

theorem addEq_iff (x y s : Word) : AddEq x y s ↔ s = x + y := by
  rw [← lanes_iff]
  constructor
  · rintro ⟨lo, next⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_add hi, bit_sum]
    induction i with
    | zero => rw [← lo, BitVec.carry_zero]; exact Bool.xor_self _
    | succ i ih =>
      rw [BitVec.carry_succ, ← ih (by omega)]
      exact (bit_carry ..).mp (next i (by omega))
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
    · intro i hi
      apply (bit_carry ..).mpr
      have hx (j : Nat) (hj : j < 32) :
          (x.getLsbD j ^^ y.getLsbD j ^^ (x+y).getLsbD j) = BitVec.carry j x y false :=
        (bit_sum ..).mp (BitVec.getLsbD_add hj x y)
      rw [hx (i+1) (by omega), hx i (by omega), BitVec.carry_succ]

def HalfEq (q : Quad) (m : Word) (rd rb : Nat) (out : Quad) : Prop :=
  ∃ midSum mixedD mixedB : Word,
    AddLanes q.a q.b midSum ∧ AddLanes midSum m (mixedD ^^^ q.d) ∧
    AddLanes q.c (mixedD.rotateRight rd) (mixedB ^^^ q.b) ∧
    out = ⟨mixedD ^^^ q.d, mixedB.rotateRight rb, mixedB ^^^ q.b, mixedD.rotateRight rd⟩

private theorem xor_right_iff (a b s : Word) : (a ^^^ b = s) ↔ a = b ^^^ s := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have v := congrArg (fun z : Word => z.getLsbD i) h
    rw [BitVec.getLsbD_xor] at v ⊢
    rw [← v]
    exact (by decide : ∀ p q : Bool, p = (q ^^ (p ^^ q))) _ _
  · rintro rfl
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor]
    exact (by decide : ∀ p q : Bool, ((p ^^ q) ^^ p) = q) _ _

private theorem unmask (a b : Word) : (a ^^^ b) ^^^ a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  exact (by decide : ∀ p q : Bool, ((p ^^ q) ^^ p) = q) _ _

theorem halfEq_iff (q : Quad) (m : Word) (rd rb : Nat) (out : Quad) :
    HalfEq q m rd rb out ↔ out = half q m rd rb := by
  simp only [HalfEq, lanes_iff, addEq_iff, xor_right_iff]
  constructor
  · rintro ⟨_, d, b, rfl, rfl, rfl, rfl⟩
    simp [half, unmask]
  · rintro rfl
    refine ⟨q.a + q.b, q.d ^^^ (q.a + q.b + m),
      q.b ^^^ (q.c + (q.d ^^^ (q.a + q.b + m)).rotateRight rd), rfl, rfl, rfl, ?_⟩
    simp [half, unmask]

def TraceEq : List HalfStep → State → State → Prop
  | [], s, t => t = s
  | op :: ops, s, t => ∃ q, HalfEq (select s op.k) op.m op.rd op.rb q ∧
      TraceEq ops (replace s op.k q) t

/-- Every satisfying sequence has the BLAKE3 state, and the functional state
always admits a sequence of satisfying intermediate words. -/
theorem traceEq_iff (ops : List HalfStep) (s t : State) :
    TraceEq ops s t ↔ t = ops.foldl advance s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => simp [TraceEq, halfEq_iff, ih, advance]

theorem compression_iff (cv : Fin 8 → Word) (m : State) (lo hi len flags : Word)
    (out : Fin 8 → Word) :
    (∃ state, TraceEq (schedule 7 m) (initial cv lo hi len flags) state ∧ digest state = out) ↔
      compress cv m lo hi len flags = out := by
  simp [traceEq_iff, compress]

private theorem next_get (ops : List HalfStep) (v : Vector Word 16) :
    (ops.foldl next v).get = ops.foldl advance v.get := by
  induction ops generalizing v with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    funext i
    change (Vector.ofFn (advance v.get op))[i.val] = advance v.get op i
    simp

private theorem get_ofFn (f : Fin n → Word) : (Vector.ofFn f).get = f := by
  funext i
  change (Vector.ofFn f)[i.val] = f i
  simp

theorem compressValue_correct (cv : CV) (msg : State) (counter length flags : Nat) :
    (compressValue cv msg counter length flags).get =
      compress cv.get msg (BitVec.ofNat 32 counter) (BitVec.ofNat 32 (counter >>> 32))
        (BitVec.ofNat 32 length) (BitVec.ofNat 32 flags) := by
  funext i
  simp [compressValue, compress, get_ofFn, next_get]

end HashBased.BLAKE3
