import Proofs.Compiler.Placement.Frames
import Proofs.Arithmetic.Binary.AddEquations

/-! Decode arbitrary-width additions directly from the three sparse matrices
of an emitted frame. Repeated pin references cancel in each Boolean form. -/
namespace Ironwood.R1CS.Circuit.PackedAdder
open JoinSplit

def parity (pins : Nat → Bool) : List Nat → Bool
  | [] => false
  | p :: ps => pins p ^^ parity pins ps

private theorem parity_fold (pins : Nat → Bool) (ps : List Nat) (acc : Bool) :
    ps.foldl (fun a p => a ^^ pins p) acc = (acc ^^ parity pins ps) := by
  induction ps generalizing acc with
  | nil => simp [parity]
  | cons p ps ih => simp [parity, ih]

theorem parity_append (pins : Nat → Bool) (a b : List Nat) :
    parity pins (a ++ b) = (parity pins a ^^ parity pins b) := by
  induction a with
  | nil => simp [parity]
  | cons x xs ih => simp [parity, ih]

/-- Inserting a repeated pin cancels it over GF(2). -/
private def toggle (p : Nat) : List Nat → List Nat
  | [] => [p]
  | q :: qs => if p = q then qs else if p < q then p :: q :: qs else q :: toggle p qs

private theorem parity_toggle (pins : Nat → Bool) (p : Nat) (ps : List Nat) :
    parity pins (toggle p ps) = (pins p ^^ parity pins ps) := by
  induction ps with
  | nil => simp [toggle, parity]
  | cons q qs ih =>
    by_cases h : p = q
    · subst q; simp [toggle, parity]
    · by_cases lt : p < q
      · simp [toggle, h, lt, parity]
      · simp [toggle, h, lt, parity, ih, Bool.xor_left_comm]

def canonical (ps : List Nat) := ps.foldr toggle []

theorem parity_canonical (pins : Nat → Bool) (ps : List Nat) :
    parity pins (canonical ps) = parity pins ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact (parity_toggle pins p _).trans (congrArg (pins p ^^ ·) ih)

private def formAt (body : ChipBody) (s : Side) (e : Nat) (expr : List Nat) : Bool :=
  let m := body.csr s
  let offset := fun i => m.offsets.toList[i]?.getD 0
  decide (m.columns.toList.extract (offset e) (offset (e+1)) = canonical expr)

private def formAtArray (body : ChipBody) (s : Side) (e : Nat) (expr : List Nat) : Bool :=
  decide (((body.csr s).pins e).toList = canonical expr)

@[csimp] private theorem formAt_array : @formAt = @formAtArray := by
  funext b s e xs
  simp only [formAt,formAtArray,CSR.pins,Array.toList_extract,Array.getElem?_toList]

private theorem formAt_sound {body : ChipBody} {s : Side} {e : Nat} {expr : List Nat}
    (h : formAt body s e expr) (pins : Nat → Bool) :
    body.evalLocal s pins e = parity pins expr := by
  unfold ChipBody.evalLocal
  rw [← Array.foldl_toList, parity_fold, Bool.false_xor]
  have he : ((body.csr s).pins e).toList = canonical expr := by
    simpa only [CSR.pins, Array.toList_extract, Array.getElem?_toList] using of_decide_eq_true h
  rw [he, parity_canonical]

def gateAt (body : ChipBody) (e : Nat) (a b c : List Nat) : Bool :=
  decide (e < 64 * body.packets) && formAt body .a e a && formAt body .b e b && formAt body .c e c

/-- Pull a checked matrix equation back to its specified parity forms. This
works in both directions, including when constructing a satisfying witness. -/
def HoldsAt (body : ChipBody) (pins : Nat → Bool) (e : Nat) : Prop :=
  (body.evalLocal .a pins e && body.evalLocal .b pins e) = body.evalLocal .c pins e

theorem gateAt_iff {body : ChipBody} {e : Nat} {a b c : List Nat}
    (h : gateAt body e a b c) (pins : Nat → Bool) :
    HoldsAt body pins e ↔ (parity pins a && parity pins b) = parity pins c := by
  simp only [gateAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,ha⟩,hb⟩,hc⟩ := h
  simp only [HoldsAt,formAt_sound ha pins,formAt_sound hb pins,formAt_sound hc pins]

theorem gateAt_sound {body : ChipBody} {e : Nat} {a b c : List Nat}
    (h : gateAt body e a b c) {pins : Nat → Bool} (sat : body.LocalHolds pins) :
    (parity pins a && parity pins b) = parity pins c := by
  have he : e < 64*body.packets := by
    simp only [gateAt,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1
  exact (gateAt_iff h pins).mp (sat ⟨e,he⟩)

abbrev PinWord := Nat → List Nat

def checkAdder (bitsAfterLow : Nat) (body : ChipBody) (off : Nat) (x y s : PinWord) : Bool :=
  gateAt body off [0] (x 0 ++ y 0 ++ s 0) [] &&
    decide (∀ i : Fin bitsAfterLow, gateAt body (off+i.val+1) (x i ++ y i) (y i ++ s i)
      (x i ++ (x (i+1 : Nat) ++ y (i+1 : Nat) ++ s (i+1 : Nat))) = true)

def decode (pins : Nat → Bool) (f : PinWord) (w : Nat) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin w => parity pins (f i))).cast (by simp)

theorem decode_bit (pins : Nat → Bool) (f : PinWord) {w i : Nat} (h : i < w) :
    (decode pins f w).getLsbD i = parity pins (f i) := by
  simp only [decode, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h, Option.getD_some]

theorem checkAdder_sound {n : Nat} {body : ChipBody} {off : Nat} {x y s : PinWord}
    (checked : checkAdder n body off x y s) {pins : Nat → Bool} (sat : body.LocalHolds pins)
    (one : pins 0 = true) : addEquations (decode pins x (n+1)) (decode pins y (n+1)) (decode pins s (n+1)) := by
  obtain ⟨low, steps⟩ := Bool.and_eq_true_iff.mp checked
  constructor
  · simpa only [decode_bit _ _ (Nat.zero_lt_succ n), parity_append, parity, one,
      Bool.xor_false, Bool.true_and]
      using gateAt_sound low sat
  · intro i hi
    have h := gateAt_sound ((of_decide_eq_true steps) ⟨i, by omega⟩) sat
    simpa only [decode_bit _ _ hi, decode_bit _ _ (show i < n+1 by omega), parity_append] using h

/-- A correct word sum satisfies every physical carry gate of a checked adder. -/
theorem checkAdder_complete {n : Nat} {body : ChipBody} {off : Nat} {x y s : PinWord}
    (checked : checkAdder n body off x y s) {pins : Nat → Bool} (one : pins 0 = true)
    (sum : decode pins s (n+1) = decode pins x (n+1) + decode pins y (n+1)) :
    ∀ i < n+1, HoldsAt body pins (off+i) := by
  obtain ⟨lo,rest⟩ := Bool.and_eq_true_iff.mp checked
  have h := (JoinSplit.addEquations_iff (Nat.zero_lt_succ _) ..).mpr sum
  intro i hi
  cases i with
  | zero =>
    apply (gateAt_iff lo pins).mpr
    simpa only [decode_bit _ _ (Nat.zero_lt_succ n),parity_append,parity,one,Bool.xor_false,Bool.true_and,
      Bool.xor_assoc] using h.1
  | succ i =>
    apply (gateAt_iff ((of_decide_eq_true rest) ⟨i,by omega⟩) pins).mpr
    simpa only [decode_bit _ _ (show i<n+1 by omega),decode_bit _ _ hi,parity_append,Bool.xor_assoc]
      using h.2 i hi

def consecutive (start : Nat) : PinWord := fun i => [start + i]

/-- Zero-pad a contiguous little-endian operand past its input width. -/
def padded (start width : Nat) : PinWord := fun k => if k < width then [start+k] else []

def literal (n : Nat) : PinWord := fun k => if n.testBit k then [0] else []

theorem decodePadded (w : Nat → Bool) (x width total : Nat) :
    decode w (padded x width) total = (decode w (consecutive x) width).setWidth total := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [decode_bit _ _ hk,BitVec.getLsbD_setWidth]
  by_cases low : k < width
  · simp only [decode_bit _ _ low,consecutive,padded,low,hk,↓reduceIte,decide_true,Bool.true_and]
  · simp [padded,low,hk,parity,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt low)]

theorem decodeLiteral {w : Nat → Bool} (one : w 0 = true) (n width : Nat) :
    decode w (literal n) width = BitVec.ofNat width n := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [decode_bit _ _ hk,BitVec.getLsbD_ofNat]
  simp only [hk,decide_true,Bool.true_and,literal]
  split <;> simp_all [parity]

end Ironwood.R1CS.Circuit.PackedAdder
