import Proofs.Hash.Blake3.Arithmetic
import Proofs.Hash.Blake3.Matrices

/-! Regenerate the scalar compression pin map from the half-G schedule and the
rank-one carry rules, including every output projection. -/
namespace HashBased.BLAKE3.Pins

abbrev Form := List Nat
abbrev Bus := Vector Form 32

private def toggle (p : Nat) : Form → Form
  | [] => [p]
  | q :: qs => if p < q then p :: q :: qs else if p = q then qs else q :: toggle p qs

def add (x y : Form) : Form := y.foldr toggle x

def eval (w : Nat → Bool) : Form → Bool
  | [] => false
  | p :: ps => (if p = 0 then true else w p) ^^ eval w ps

private theorem swap3 (a b c : Bool) : (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by decide +revert

private theorem eval_toggle (w : Nat → Bool) (p : Nat) (f : Form) :
    eval w (toggle p f) = ((if p = 0 then true else w p) ^^ eval w f) := by
  induction f with
  | nil => simp [toggle, eval]
  | cons q qs ih =>
    simp only [toggle]
    split
    · rfl
    · split
      · rename_i h
        subst p
        simp [eval]
      · simp only [eval, ih]
        exact swap3 _ _ _

theorem eval_add (w : Nat → Bool) (x y : Form) :
    eval w (add x y) = (eval w x ^^ eval w y) := by
  induction y with
  | nil => simp [add, eval]
  | cons p ps ih =>
    simp only [add, List.foldr_cons] at *
    rw [eval_toggle, ih]
    simp only [eval]
    exact swap3 _ _ _

structure Equation where
  a : Form
  b : Form
  c : Form
  deriving BEq, Inhabited

def Equation.Holds (r : Equation) (w : Nat → Bool) : Prop :=
  (eval w r.a && eval w r.b) = eval w r.c

def word (w : Nat → Bool) (v : Bus) : Word := Epoch.Matrices.pack fun i => eval w (v.get i)

theorem word_bit (w : Nat → Bool) (v : Bus) (i : Nat) (h : i < 32) :
    (word w v).getLsbD i = eval w v[i] := by
  rw [BitVec.getLsbD_eq_getElem (h := h)]
  exact Epoch.Matrices.get_pack _ ⟨i,h⟩

def low (x y s : Bus) : Equation := ⟨[0], add (add x[0] y[0]) s[0], []⟩

def carry (x y s : Bus) (i : Fin 31) : Equation :=
  let k := i.val
  ⟨add x[k] y[k], add y[k] s[k], add x[k] (add (add x[k+1] y[k+1]) s[k+1])⟩

def addRows (x y s : Bus) : List Equation :=
  let r := low x y s
  (if r.b.isEmpty then [] else [r]) ++ List.ofFn (carry x y s)

private theorem low_holds (x y s : Bus) (w : Nat → Bool) :
    (low x y s).Holds w ↔ (eval w x[0] ^^ eval w y[0]) = eval w s[0] := by
  simp only [low, Equation.Holds, eval, eval_add, ite_true, Bool.xor_false, Bool.true_and]
  generalize eval w x[0] = p
  generalize eval w y[0] = q
  generalize eval w s[0] = r
  decide +revert

theorem rows_iff (x y s : Bus) (w : Nat → Bool) :
    (∀ r ∈ addRows x y s, r.Holds w) ↔ word w s = word w x + word w y := by
  rw [← addEq_iff, ← lanes_iff]
  unfold addRows
  simp only [List.mem_append, List.mem_ofFn]
  constructor
  · intro h
    constructor
    · simp only [word_bit w _ 0 (by decide)]
      apply (low_holds ..).mp
      by_cases he : (low x y s).b.isEmpty = true
      · have hb : (low x y s).b = [] := List.isEmpty_iff.mp he
        change (eval w [0] && eval w (low x y s).b) = eval w []
        rw [hb]; rfl
      · exact h _ (Or.inl (by simp [he]))
    · intro i hi
      have hv := h _ (Or.inr ⟨⟨i,hi⟩, rfl⟩)
      simpa only [carry, Equation.Holds, eval_add, word_bit w _ i (by omega),
        word_bit w _ (i+1) (by omega)] using hv
  · rintro ⟨lo,rest⟩
    intro r mem
    rcases mem with mem | ⟨i, rfl⟩
    · split at mem
      · simp at mem
      · have hr : r = low x y s := by simpa using mem
        subst r
        exact (low_holds ..).mpr (by simpa only [word_bit w _ 0 (by decide)] using lo)
    · simpa only [carry, Equation.Holds, eval_add, word_bit w _ i.val (by omega),
        word_bit w _ (i.val+1) (by omega)] using rest i.val i.isLt


def pins (base : Nat) : Bus := Vector.ofFn fun i => [base+i.val]
def xorBus (x y : Bus) : Bus := Vector.ofFn fun i => add (x.get i) (y.get i)
def rotate (x : Bus) (k : Nat) : Bus := Vector.ofFn fun i =>
  if h : i.val < 32 - k%32 then x[k%32+i.val] else x[i.val-(32-k%32)]
def literal (v : Word) : Bus := Vector.ofFn fun i => if v.getLsbD i.val then [0] else []

theorem word_xor (w : Nat → Bool) (x y : Bus) :
    word w (xorBus x y) = word w x ^^^ word w y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, word_bit w _ i hi, xorBus, Vector.getElem_ofFn, eval_add]
  rfl

theorem word_rotate (w : Nat → Bool) (x : Bus) (k : Nat) :
    word w (rotate x k) = (word w x).rotateRight k := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem, word_bit _ _ _ hi, BitVec.getElem_rotateRight]
  simp only [rotate, Vector.getElem_ofFn]
  split <;> simp only [← BitVec.getLsbD_eq_getElem] <;> symm <;> apply word_bit

abbrev Banks := Vector Bus 16
def inputState : Banks := Vector.ofFn fun i =>
  if i.val < 8 then pins (1+32*i.val)
  else if i.val < 12 then literal ((#v[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a] :
    Vector Word 4).get (Fin.ofNat 4 i.val))
  else pins (769 + 32*(i.val-12))
def message : Banks := Vector.ofFn fun i => pins (257+32*i.val)

/-- Symbolic wire addresses are independent of the witness. One half-G owns
31 fresh high sum bits and two full 32-bit XOR-masked sums. -/
structure HalfResult where
  banks : Banks
  equations : List Equation

def emitHalfAt (s : Banks) (op : HalfStep) (mid mixedD mixedB : Bus) (msgBank : Banks) : HalfResult := Id.run do
  let (a,b,c,d) := op.k
  let av := s.get a
  let bv := s.get b
  let cv := s.get c
  let dv := s.get d
  let msg := msgBank.get (Fin.ofNat 16 op.m.toNat)
  let ao := xorBus mixedD dv
  let do' := rotate mixedD op.rd
  let co := xorBus mixedB bv
  let bo := rotate mixedB op.rb
  let next := Vector.ofFn fun i =>
    if i = a then ao else if i = b then bo else if i = c then co else if i = d then do' else s.get i
  return ⟨next, addRows av bv mid ++ addRows mid msg ao ++ addRows cv do' co⟩

def emitHalf (s : Banks) (op : HalfStep) (base : Nat) (msgBank : Banks := message) : HalfResult :=
  let mid := Vector.ofFn fun (i : Fin 32) => if i.val = 0 then add (s.get op.k.1)[0] (s.get op.k.2.1)[0]
    else [base+i.val-1]
  emitHalfAt s op mid (pins (base+31)) (pins (base+63)) msgBank

def symbolicSteps := schedule 7 fun i => BitVec.ofNat 32 i.val

def emitTrace (ops : List HalfStep) (s : Banks) (base : Nat) (msgBank : Banks := message) : Banks × List Equation :=
  match ops with
  | [] => (s, [])
  | op :: rest =>
    let h := emitHalf s op base msgBank
    let tail := emitTrace rest h.banks (base+95) msgBank
    (tail.1, h.equations ++ tail.2)

def outputForm (s : Banks) (p : Fin 256) : Form :=
  let j := Fin.ofNat 8 (p.val / 32)
  let k := Fin.ofNat 32 p.val
  add ((s.get (Fin.ofNat 16 j.val)).get k) ((s.get (Fin.ofNat 16 (j.val+8))).get k)

def outputs (s : Banks) : Array (Array Nat) :=
  Array.ofFn fun p : Fin 256 => (outputForm s p).toArray

def matchesRows (b : Epoch.Matrices.Body) (rows : Array Equation) : Bool :=
  b.a.offsets.size == rows.size+1 && b.b.offsets.size == rows.size+1 &&
  b.c.offsets.size == rows.size+1 && (List.finRange rows.size).all fun i =>
    b.a.form i == rows[i].a.toArray && b.b.form i == rows[i].b.toArray &&
    b.c.form i == rows[i].c.toArray

def compareBody (b : Epoch.Matrices.Body) (rows : Array Equation)
    (expectedOutput : Array (Array Nat)) (variables : Nat) (packets : Array Nat) (inputs : Nat := 896) :
    Except String Unit :=
  if !(b.inputs == inputs && b.variables == variables && b.calls.isEmpty) then
    .error "compression interface mismatch"
  else if b.packets != packets then .error "compression packet layout differs"
  else if !matchesRows b rows then .error "compression matrix entries differ"
  else if b.output != expectedOutput then .error "compression output pins differ"
  else .ok ()

theorem compared_exact (b : Epoch.Matrices.Body) (rows : Array Equation)
    (out : Array (Array Nat)) (vars : Nat) (packets : Array Nat) (ins : Nat)
    (h : compareBody b rows out vars packets ins = .ok ()) :
    matchesRows b rows = true ∧ b.output = out := by
  unfold compareBody at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> simp_all

def checkCompression (b : Epoch.Matrices.Body) : Except String Unit := do
  let compiled := emitTrace symbolicSteps inputState 897
  let eqs := compiled.2.toArray
  compareBody b eqs (outputs compiled.1) (896 + 95 * symbolicSteps.length) (Array.range (eqs.size+1))

end HashBased.BLAKE3.Pins
