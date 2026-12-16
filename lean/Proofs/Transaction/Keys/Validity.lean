import Proofs.Compiler.AffineEquality
import Proofs.Arithmetic.Binary.PackedAdder

/-! Check the product gates used by `jsKeys` to exclude the identity authorization
point and zero viewing keys. Under an all-zero input every complemented input and
each derived product is true, contradicting the final equality. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.KeyValidity

private def source (x width t i : Nat) (pins : List Nat) : Bool :=
  match pins with
  | [p] => decide (t ≤ p ∧ p < t+i)
  | [0,p] => decide (x ≤ p ∧ p < x+width)
  | _ => false

private def step (b : ChipBody) (e x width t i : Nat) : Bool :=
  decide (e+i < 64*b.packets) &&
    source x width t i (b.localA.pins (e+i)).toList &&
    source x width t i (b.localB.pins (e+i)).toList &&
    b.localC.pins (e+i) == #[t+i]

def check (b : ChipBody) (e x width t : Nat) : Bool :=
  1 < width && (List.range (width-1)).all (step b e x width t) &&
    equalityGate b (e+(width-1)) (t+(width-2)) none

/-- Locate a candidate by its first product. All remaining gates are subsequently
checked by the proof predicate. -/
def locate (b : ChipBody) (x width : Nat) : Option (Nat × Nat) := Id.run do
  for e in [:64*b.packets] do
    if b.localA.pins e == #[0,x] then
      if let #[t] := b.localC.pins e then
        if check b e x width t then return some (e,t)
  return none

private def parity (w : Nat → Bool) (pins : List Nat) := pins.foldl (fun acc p => acc ^^ w p) false

private theorem source_sound {w : Nat → Bool} (one : w 0 = true)
    (zero : ∀ p, x ≤ p → p < x+width → w p = false)
    (prior : ∀ p, t ≤ p → p < t+i → w p = true) {pins : List Nat}
    (ok : source x width t i pins) : parity w pins = true := by
  cases pins with
  | nil => contradiction
  | cons p ps =>
    cases ps with
    | nil =>
      have h : t ≤ p ∧ p < t+i := of_decide_eq_true ok
      simp [parity,prior p h.1 h.2]
    | cons q qs =>
      cases p with
      | succ p => cases qs <;> simp [source] at ok
      | zero =>
        cases qs with
        | cons => contradiction
        | nil =>
          have h : x ≤ q ∧ q < x+width := of_decide_eq_true ok
          simp [parity,one,zero q h.1 h.2]

/-- One returned key bit must be set in every satisfying frame instance. -/
theorem sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0 = true)
    {e x width t : Nat} (ok : check b e x width t) :
    ∃ k : Fin width, w (x+k.val) = true := by
  obtain ⟨⟨nontrivial,steps⟩,last⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  have bound : 1 < width := of_decide_eq_true nontrivial
  apply Classical.byContradiction
  intro none
  have zero (p : Nat) (hx : x ≤ p) (hp : p < x+width) : w p = false := by
    cases h : w p
    · rfl
    · exact False.elim (none ⟨⟨p-x,by omega⟩,by rwa [show x + (p-x) = p by omega]⟩)
  have before (i : Nat) (hi : i ≤ width-1) : ∀ p, t ≤ p → p < t+i → w p = true := by
    induction i with
    | zero => omega
    | succ i ih =>
      intro p ht hpi
      have prior := ih (by omega)
      by_cases old : p < t+i
      · exact prior p ht old
      have h := List.all_eq_true.mp steps i (List.mem_range.mpr (by omega))
      simp only [step,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨⟨⟨legal,a⟩,b'⟩,c⟩ := h
      have g := sat ⟨e+i,legal⟩
      simp only [ChipBody.evalLocal,ChipBody.csr,← Array.foldl_toList] at g
      change (parity w (b.localA.pins (e+i)).toList && parity w (b.localB.pins (e+i)).toList) =
        parity w (b.localC.pins (e+i)).toList at g
      rw [source_sound one zero prior a,source_sound one zero prior b',c] at g
      have hp : p = t+i := by omega
      simpa [parity,hp] using g.symm
  have contradiction := equalityGate_sound last sat one
  simp only [Option.map_none,Option.getD_none] at contradiction
  rw [before (width-1) (by omega) (t+(width-2)) (by omega) (by omega)] at contradiction
  contradiction

/-- Read the checked key bus as a little-endian integer in an arbitrary
satisfying transaction. -/
theorem placed {C : ChipCircuit} {g : ChipGroup} {i e x width t : Nat}
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (member : g ∈ C.groups.toList) (active : i < g.invocations) (ok : check g.body e x width t) :
    PackedAdder.decode (g.pinVal W i) (PackedAdder.consecutive x) width ≠ 0 := by
  obtain ⟨k,nonzero⟩ := sound (C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1 ok
  intro zero
  have bit := congrArg (fun v : BitVec width => v.getLsbD k.val) zero
  rw [PackedAdder.decode_bit _ _ k.isLt] at bit
  simp [PackedAdder.consecutive,PackedAdder.parity,nonzero] at bit

end Ironwood.R1CS.Circuit.JoinSplit.KeyValidity
