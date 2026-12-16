import Proofs.Arithmetic.Reduction.WitnessTrace

/-! Construct witnesses for compiled Boolean gates whose output is freshly
allocated. The sparse forms may also read arbitrary earlier pins. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Forward
open PackedAdder Reduction

private def source (b : ChipBody) (side : Side) (e : Nat) := ((b.csr side).pins e).toList

private def productGate (b : ChipBody) (e dst : Nat) :=
  let a := source b .a e
  let c := source b .b e
  let rest := (source b .c e).erase dst
  (a++c++rest).all (·<dst) && gateAt b e a c (dst::rest)

theorem stable {w v : Nat → Bool} {pin : Nat} (agree : Agree pin w v)
    (form : List Nat) (bound : form.all (·<pin)) : parity w form=parity v form := by
  induction form with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at bound
    simp only [parity,agree _ bound.1,ih bound.2]

private def write (w : Nat → Bool) (pin : Nat) (value : Bool) := fun i => if pin=i then value else w i

private theorem extendProduct {b : ChipBody} {e pin : Nat} (ok : productGate b e pin) (w : Nat → Bool) :
    ∃ v, Agree pin w v ∧ ∀ z, Agree (pin+1) v z → HoldsAt b z e := by
  simp only [productGate,List.all_append,Bool.and_eq_true] at ok
  let rest := (source b .c e).erase pin
  let value := (parity w (source b .a e) && parity w (source b .b e)) ^^ parity w rest
  let v := write w pin value
  have keep : Agree pin w v := fun i hi => by simp [v,write,show pin≠i by omega]
  refine ⟨v,keep,fun z hz => ?_⟩
  have old := agree_trans keep (agree_lower hz (Nat.le_add_right ..))
  have bit : z pin=value := by rw [←hz pin (by omega)];simp [v,write]
  apply (gateAt_iff ok.2 z).mpr
  simp only [parity,bit,←stable old _ ok.1.1.1,←stable old _ ok.1.1.2,←stable old _ ok.1.2]
  simp only [value,rest,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

/-- A zero right-hand side also allows solving a fresh pin in the
second factor. This is the least-significant-bit gate of a binary adder. -/
private def zeroGate (b : ChipBody) (e pin : Nat) :=
  let rest := (source b .b e).erase pin
  rest.all (·<pin) && gateAt b e (source b .a e) (pin::rest) []

def gate (b : ChipBody) (e pin : Nat) := productGate b e pin || zeroGate b e pin

private theorem extend {b : ChipBody} {e pin : Nat} (ok : gate b e pin) (w : Nat → Bool) :
    ∃ v, Agree pin w v ∧ ∀ z, Agree (pin+1) v z → HoldsAt b z e := by
  rcases Bool.or_eq_true_iff.mp ok with prod|zero
  · exact extendProduct prod w
  · obtain ⟨before,checked⟩ := Bool.and_eq_true_iff.mp zero
    let rest := (source b .b e).erase pin
    let v := write w pin (parity w rest)
    have kept : Agree pin w v := fun i hi => by simp [v,write,show pin≠i by omega]
    refine ⟨v,kept,fun z hz => ?_⟩
    apply (gateAt_iff checked z).mpr
    have earlier := agree_trans kept (agree_lower hz (Nat.le_add_right ..))
    have bit : z pin=parity w rest := by rw [←hz pin (by omega)];simp [v,write]
    change (_ && (z pin ^^ parity z rest))=false
    rw [bit,←stable earlier rest before,Bool.xor_self,Bool.and_false]

def check (b : ChipBody) (e pin n : Nat) := (List.range n).all fun i => gate b (e+i) (pin+i)

/-- Extends the given witness for a whole physical sequence. Its gate
equations remain true after further allocations above the last output pin. -/
theorem complete {b : ChipBody} {e pin n : Nat} (ok : check b e pin n) (w : Nat → Bool) :
    ∃ v, Agree pin w v ∧ ∀ z, Agree (pin+n) v z → ∀ i<n, HoldsAt b z (e+i) := by
  induction n with
  | zero => exact ⟨w,fun _ _ => rfl,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    have sub : check b e pin n := List.all_eq_true.mpr fun i hi =>
      List.all_eq_true.mp ok i (List.mem_range.mpr (by have := List.mem_range.mp hi;omega))
    obtain ⟨v,hv,prev⟩ := ih sub
    obtain ⟨u,hu,last⟩ := extend (List.all_eq_true.mp ok n (List.mem_range.mpr (by omega))) v
    refine ⟨u,agree_trans hv (agree_lower hu (Nat.le_add_right ..)),fun z ext i hi => ?_⟩
    have zgood : Agree (pin+n+1) u z := by simpa only [Nat.add_assoc] using ext
    by_cases low : i<n
    · exact prev z (agree_trans hu (agree_lower zgood (by omega))) i low
    · have endEq : i=n := by omega
      exact endEq ▸ last z zgood

end Ironwood.R1CS.Circuit.JoinSplit.Forward
