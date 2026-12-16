import Proofs.Compiler.Witness.Assembly
import Mathlib.Data.Fin.Basic

namespace Ironwood.R1CS.Circuit.JoinSplit.BusWriter

structure Region where
  start : Nat
  width : Nat

def Region.contains (r : Region) (p : Nat) := decide (r.start≤p ∧ p<r.start+r.width)

def valid {n} (bus : Fin n → Region) (capacity : Nat) : Bool :=
  (List.finRange n).all fun i =>
    decide (0<(bus i).start ∧ (bus i).start+(bus i).width≤capacity+1) &&
    (List.finRange n).all (fun j => decide (i=j ∨ (bus i).start+(bus i).width≤(bus j).start ∨
      (bus j).start+(bus j).width≤(bus i).start))

def write {n} (bus : Fin n → Region) (data : Fin n → Nat → Bool) (old : Nat → Bool) (p : Nat) :=
  match (List.finRange n).find? (fun i => (bus i).contains p) with
  | none => old p
  | some i => data i (p-(bus i).start)

private theorem checked {n bus capacity} (ok : @valid n bus capacity) (i : Fin n) :
    0<(bus i).start ∧ (bus i).start+(bus i).width≤capacity+1 ∧ ∀ j,
      i=j ∨ (bus i).start+(bus i).width≤(bus j).start ∨ (bus j).start+(bus j).width≤(bus i).start := by
  obtain ⟨range,others⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_finRange i))
  obtain ⟨a,b⟩ := of_decide_eq_true range
  exact ⟨a,b,fun j => of_decide_eq_true (List.all_eq_true.mp others j (List.mem_finRange j))⟩

theorem atBit {n bus capacity} (ok : @valid n bus capacity) (data old) (i : Fin n) (k : Nat)
    (within : k<(bus i).width) : write bus data old ((bus i).start+k)=data i k := by
  unfold write
  split
  next missed =>
    have h := List.find?_eq_none.mp missed i (List.mem_finRange _)
    simp [Region.contains,within] at h
  next j hit =>
    have inside : (bus j).start≤(bus i).start+k ∧ (bus i).start+k<(bus j).start+(bus j).width :=
      of_decide_eq_true (show (bus j).contains ((bus i).start+k)=true from List.find?_some (p:=fun a => (bus a).contains ((bus i).start+k)) hit)
    rcases (checked ok i).2.2 j with rfl|disjoint|disjoint
    · simp
    · omega
    · omega

theorem address {n bus capacity} (ok : @valid n bus capacity) (i : Fin n) {k : Nat} (hk : k<(bus i).width) :
    (bus i).start+k≤capacity := by have := (checked ok i).2.1;omega

theorem unit {n bus capacity} (ok : @valid n bus capacity) (data old) :
    write bus data old 0=old 0 := by
  unfold write
  split
  · rfl
  next j hit =>
    have inside : (bus j).start≤0 ∧ 0<(bus j).start+(bus j).width :=
      of_decide_eq_true (show (bus j).contains 0=true from List.find?_some (p:=fun a => (bus a).contains 0) hit)
    have := (checked ok j).1
    omega

end Ironwood.R1CS.Circuit.JoinSplit.BusWriter
