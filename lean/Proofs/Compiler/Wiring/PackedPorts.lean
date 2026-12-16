import Proofs.Compiler.Witness.Read
import Proofs.Compiler.Gates

/-! Word operations for the IWK1 copy evaluator. The reference semantics
expands each port into 64 arrays of bit references. This evaluator reads
each whole word or slice once, including the affine unit contribution. -/
namespace Ironwood.R1CS.PackedPorts
open Circuit.JoinSplit

variable {n : Nat} (w : Witness n)

def slice (r : BitRun) : Word :=
  let mask := (BitVec.allOnes r.len).setWidth 64
  ((wordAt w r.word >>> r.srcBit) &&& mask) <<< r.dstLane

def eval (port : Port) : Word :=
  let mask := if w.bit 0 0 then port.constMask else 0#64
  let full := port.words.foldl (fun v i => v ^^^ wordAt w i) mask
  port.runs.foldl (fun v r => v ^^^ slice w r) full

/-- In addition to mathematical equality, check the ranges needed by a
native implementation with 64-bit shifts and direct witness indexing. -/
def fits (C : ChipCircuit) := C.ports.toList.all fun p =>
  p.words.toList.all (· < C.numWords) && p.runs.toList.all fun r =>
    decide (r.word < C.numWords ∧ 0 < r.len ∧ r.srcBit + r.len ≤ 64 ∧ r.dstLane + r.len ≤ 64)

theorem ranges {C : ChipCircuit} (ok : fits C) {p : Port} (hp : p ∈ C.ports) :
    (∀ i ∈ p.words, i < C.numWords) ∧ ∀ r ∈ p.runs,
      r.word < C.numWords ∧ 0 < r.len ∧ r.srcBit + r.len ≤ 64 ∧ r.dstLane + r.len ≤ 64 := by
  simp only [fits,List.all_eq_true,Array.mem_toList_iff,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok p hp

private theorem word_bit (i k : Nat) : (wordAt w i).getLsbD k = w.bit i k := by
  by_cases h : i < n <;> simp [wordAt,Witness.bit,h]

theorem slice_bit (r : BitRun) (k : Fin 64) :
    (slice w r).getLsbD k.val =
    if r.dstLane ≤ k.val && k.val < r.dstLane + r.len then
      w.bit r.word (r.srcBit + (k.val-r.dstLane)) else false := by
  rw [slice,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes,BitVec.getLsbD_ushiftRight,word_bit]
  apply Bool.eq_iff_iff.mpr
  split <;> simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at * <;>
    grind

private theorem push (a : BitForm) (r : BitRef) :
    evalBitForm w (a.push r) = (evalBitForm w a ^^ w.bit r.word r.bit) := by
  simp [evalBitForm]

private theorem words (k : Fin 64) (xs : List Nat) (v : Word) (a : BitForm)
    (eq : v.getLsbD k.val=evalBitForm w a) :
    (xs.foldl (fun x i => x ^^^ wordAt w i) v).getLsbD k.val =
      evalBitForm w (xs.foldl (fun x i => x.push ⟨i,k.val⟩) a) := by
  induction xs generalizing v a with
  | nil => exact eq
  | cons x xs ih =>
    apply ih
    rw [BitVec.getLsbD_xor,eq,word_bit,push]

private theorem runs (k : Fin 64) (xs : List BitRun) (v : Word) (a : BitForm)
    (eq : v.getLsbD k.val=evalBitForm w a) :
    (xs.foldl (fun x r => x ^^^ slice w r) v).getLsbD k.val =
      evalBitForm w (xs.foldl (fun x r =>
        if r.dstLane ≤ k.val && k.val < r.dstLane + r.len then
          x.push ⟨r.word,r.srcBit + (k.val-r.dstLane)⟩ else x) a) := by
  induction xs generalizing v a with
  | nil => exact eq
  | cons x xs ih =>
    apply ih
    rw [BitVec.getLsbD_xor,eq,slice_bit]
    split <;> rename_i h <;> simp only [h,Bool.false_eq_true,↓reduceIte,push,Bool.xor_false]

theorem eval_eq (p : Port) : eval w p = evalPacketRow w p.toPacketRow := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let k : Fin 64 := ⟨i,hi⟩
  rw [show i=k.val from rfl,evalPacketRow_getLsbD]
  simp only [eval,Port.toPacketRow,←Array.foldl_toList]
  apply runs
  apply words
  cases unit : w.bit 0 0 <;> cases mask : p.constMask.getLsbD k.val <;>
    simp only [↓reduceIte,Bool.false_eq_true,mask,BitVec.getLsbD_zero,evalBitForm_empty] <;>
    simp [evalBitForm,unit]

/-- A check of only the active frame instances and stored ports.
No materialization of the global matrices or traversal of padding is needed. -/
def Holds (C : ChipCircuit) (pub : Witness C.publicWords) (W : Witness C.numWords) :=
  C.toInstance.PublicHolds pub W ∧
  (∀ g ∈ C.groups.toList, ∀ i < g.invocations, g.body.LocalHolds (g.pinVal W i)) ∧
  ∀ p ∈ C.ports, eval W p = 0#64

theorem holds_iff {C : ChipCircuit} (place : checkFramePlacement C.numPackets 0 C.groups.toList)
    (cap : C.ports.size ≤ C.numPorts) (pub : Witness C.publicWords) (W : Witness C.numWords) :
    Holds C pub W ↔ C.Satisfies pub W := by
  constructor
  · rintro ⟨pubOK,frames,ports⟩
    refine ⟨pubOK,C.gates_of_checkedFrames W place frames,fun p => ?_⟩
    change evalPacketRow W ((C.ports[p.val]?.getD (⟨#[],#[],0#64⟩ : Port)).toPacketRow) = _
    by_cases h : p.val < C.ports.size
    · rw [Array.getElem?_eq_getElem h,Option.getD_some,←eval_eq]
      exact ports _ (Array.getElem_mem h)
    · rw [Array.getElem?_eq_none (by omega),Option.getD_none,←eval_eq]
      simp [eval]
  · intro sat
    refine ⟨sat.1,fun _ hg _ hi => C.frameHolds_of_checkedPlacement place sat hg hi,?_⟩
    intro p hp
    obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp hp
    rw [eval_eq]
    simpa only [ChipCircuit.toInstance,Array.getElem?_eq_getElem h,Option.getD_some] using
      sat.2.2 ⟨i,Nat.lt_of_lt_of_le h cap⟩

end Ironwood.R1CS.PackedPorts
