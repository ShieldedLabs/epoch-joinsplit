import Proofs.Compiler.AffineEquality
import Proofs.Transaction.Root.Wiring

/-! The full transaction exposes each input nullifier and each output
commitment coordinate. Exactly 255 bits come from the corresponding child.
The root constrains the unused top bit of each 32-byte encoding to zero. -/
namespace Ironwood.R1CS.Circuit.JoinSplit

inductive Published where | nullifier | commitment deriving DecidableEq

def Published.start (f : Published) (j : Fin 2) : Nat :=
  256*((match f with | .nullifier => 1 | .commitment => 3)+j.val)

def Published.resultPin (f : Published) (j : Fin 2) : Nat :=
  match f with
  | .nullifier => Connection.inputReturn j + 574
  | .commitment => Connection.outputReturn j

def Published.producer (f : Published) (g : RootGroups) (j : Fin 2) : BitBus :=
  match f with
  | .nullifier => groupBus g.input j.val g.pins.nf
  | .commitment => groupBus g.output j.val g.pins.outputCmx

private def Published.gate (f : Published) (j : Fin 2) (k : Nat) : Nat :=
  512*j.val+(match f with | .nullifier => 0 | .commitment => 256)+k

def Published.checkBit (f : Published) (j : Fin 2) (k : Nat) (C : ChipCircuit) (w : Copies)
    (g : RootGroups) : Bool :=
  let p := f.start j
  let src := f.producer g j k
  let ret := groupBus g.root 0 (f.resultPin j) k
  let publicRef := publicBus p k
  let rootRef := groupBus g.root 0 (1+p) k
  let other := if k < 255 then some (f.resultPin j + k) else none
  (w publicRef rootRef).binds C publicRef rootRef &&
    equalityGate g.root.body (f.gate j k) (1+p+k) other &&
    (if k < 255 then (w src ret).binds C src ret else true)

def checkPublished (C : ChipCircuit) (w : Copies) (g : RootGroups) : Bool :=
  [Published.nullifier,.commitment].all fun f => (List.finRange 2).all fun j =>
    (List.range 256).all fun k => f.checkBit j k C w g

/-- The public witness prefix agrees with the 255 producer bits and a zero
padding bit at all four published coordinates. -/
theorem publishedBit_sound {C : ChipCircuit} {w : Copies} {g : RootGroups}
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (checked : checkPublished C w g) (hg : g.root ∈ C.groups.toList) (hi : 0 < g.root.invocations)
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W)
    (f : Published) (j : Fin 2) (k : Nat) (hk : k < 256) :
    BitRefValue W (publicBus (f.start j) k) =
      if k < 255 then BitRefValue W (f.producer g j k) else false := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked f
    (by cases f <;> simp)) j (List.mem_finRange j)) k (List.mem_range.mpr hk)
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,he⟩ := Bool.and_eq_true_iff.mp h₁
  have a := CopyLane.binds_sound sat hp
  have b := equalityGate_sound he (C.frameHolds_of_checkedPlacement layout sat hg hi) sat.1.2.2.1
  by_cases hlow : k < 255
  · simp only [ite_eq_left hlow, Option.map_some, Option.getD_some] at h₂ b ⊢
    exact a.trans (b.trans (CopyLane.binds_sound sat h₂).symm)
  · simp only [ite_eq_right hlow, Option.map_none, Option.getD_none] at b ⊢
    exact a.trans b

end Ironwood.R1CS.Circuit.JoinSplit
