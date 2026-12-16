import Proofs.Recovery.Soundness

/-! Transpose the inputs of several frame invocations and evaluate each
linear form once across the batch. The pin order can change when entries
are grouped by source word. Keep multiplicity, including the unit pin. -/
namespace Ironwood.Recovery.Batched
open Ironwood.R1CS Ironwood.R1CS.Circuit.JoinSplit

/-- A program after grouping, before coalescing entries into bit masks. -/
structure Program (body : ChipBody) where
  pins : Side → Nat → List Nat
  grouped : ∀ s e, (pins s e).Perm (((body.csr s).pins e).toList)

/-- Each accumulator coordinate belongs to a different frame invocation. -/
def evaluate {n : Nat} (g : ChipGroup) (W : Witness n) (first width : Nat)
    (pins : List Nat) : Fin width → Bool :=
  pins.foldl (fun v pin j => v j ^^ g.pinVal W (first+j.val) pin) (fun _ => false)

theorem coordinate {n : Nat} {g : ChipGroup} (program : Program g.body)
    (W : Witness n) (first width : Nat) (side : Side) (e : Nat) (j : Fin width) :
    evaluate g W first width (program.pins side e) j =
      g.body.evalLocal side (g.pinVal W (first+j.val)) e := by
  let read := g.pinVal W (first+j.val)
  have projection (xs : List Nat) (v : Fin width → Bool) :
      xs.foldl (fun acc p k => acc k ^^ g.pinVal W (first+k.val) p) v j =
      xs.foldl (fun acc p => acc ^^ read p) (v j) := by
    induction xs generalizing v with
    | nil => rfl
    | cons p xs ih => exact ih _
  unfold evaluate ChipBody.evalLocal
  rw [projection, ← Array.foldl_toList]
  apply (program.grouped side e).foldl_eq'
  intro x _ y _ b
  rw [Bool.xor_assoc, Bool.xor_assoc, Bool.xor_comm (read x)]

/-- Any sequence of batches covering exactly the invocations. This
allows splitting a group at tile boundaries without cross-tile carries. -/
def check {n : Nat} (g : ChipGroup) (program : Program g.body) (W : Witness n) :
    Nat → List Nat → Prop
  | _, [] => True
  | first, width :: rest =>
    (∀ e : Fin (64 * g.body.packets), ∀ j : Fin width,
      let atSide := fun s => evaluate g W first width (program.pins s e.val) j
      (atSide .a && atSide .b) = atSide .c) ∧
    check g program W (first+width) rest

theorem check_iff {n : Nat} (g : ChipGroup) (program : Program g.body)
    (W : Witness n) (first : Nat) (widths : List Nat) :
    check g program W first widths ↔
      ∀ i, first ≤ i → i < first + widths.sum → g.body.LocalHolds (g.pinVal W i) := by
  induction widths generalizing first with
  | nil =>
    simp [check]
    intro i lo hi
    omega
  | cons width rest ih =>
    rw [check, ih, List.sum_cons, ← Nat.add_assoc]
    simp only [coordinate program]
    constructor
    · rintro ⟨batch, tail⟩ i lo hi
      by_cases small : i < first + width
      · intro e
        have h := batch e ⟨i-first, by omega⟩
        simpa only [Nat.add_sub_of_le lo] using h
      · exact tail i (by omega) hi
    · intro h
      exact ⟨fun e j => h (first+j.val) (by omega) (by omega) e,
        fun i lo hi => h i (by omega) hi⟩

structure Plan (g : ChipGroup) where
  program : Program g.body
  widths : List Nat
  covers : widths.sum = g.invocations

/-- Word zero holds the unit bit. Local data pins start at one. Within
a word any order is valid, so use a stable sort as a reference ordering. -/
private def sourceWord (p : Nat) := if p = 0 then 0 else 1 + (p - 1) / 64

def byWord (body : ChipBody) : Program body where
  pins s e := ((body.csr s).pins e).toList.mergeSort
    (fun x y => decide (sourceWord x ≤ sourceWord y))
  grouped _ _ := List.mergeSort_perm _ _

/-- Greedy dispatch for the part of a group contained in a packet tile. -/
def batches (n : Nat) : List Nat :=
  if 8 ≤ n then 8 :: batches (n-8)
  else if 4 ≤ n then 4 :: batches (n-4)
  else if 2 ≤ n then 2 :: batches (n-2)
  else if n = 1 then [1] else []
termination_by n

theorem batches_sum (n : Nat) : (batches n).sum = n := by
  fun_induction batches n <;> simp_all
  omega

private theorem tiled_sum (tiles : List Nat) : (tiles.flatMap batches).sum = tiles.sum := by
  induction tiles with
  | nil => rfl
  | cons n ns ih => simp [batches_sum, ih]

def tiled (g : ChipGroup) (tiles : List Nat) (covers : tiles.sum = g.invocations) : Plan g :=
  ⟨byWord g.body, tiles.flatMap batches, (tiled_sum tiles).trans covers⟩

variable {C : ChipCircuit}

def Holds (plan : ∀ g : ChipGroup, g ∈ C.groups.toList → Plan g)
    (pub : Witness C.publicWords) (W : Witness C.numWords) : Prop :=
  C.toInstance.PublicHolds pub W ∧
  (∀ g, ∀ h : g ∈ C.groups.toList, check g (plan g h).program W 0 (plan g h).widths) ∧
  ∀ p ∈ C.ports, PackedPorts.eval W p = 0#64

theorem holds_iff (plan : ∀ g : ChipGroup, g ∈ C.groups.toList → Plan g)
    (pub : Witness C.publicWords) (W : Witness C.numWords) :
    Holds plan pub W ↔ PackedPorts.Holds C pub W := by
  simp only [Holds, PackedPorts.Holds, check_iff, Plan.covers, Nat.zero_add,
    Nat.zero_le, true_implies]

theorem sound (cert : Certificate C)
    (plan : ∀ g : ChipGroup, g ∈ C.groups.toList → Plan g)
    (bytes : HashBased.Bytes 200) (W : Witness C.numWords)
    (sat : Holds plan (Public.packFor cert.publicSize bytes) W) :
    ∃ (s : RecoveryJoinSplit.Statement) (t : RecoveryJoinSplit.Transfer),
      extract cert bytes W = some (s, t) ∧ s.encode = bytes ∧
      RecoveryJoinSplit.opens RecoveryJoinSplit.Orchard.parameters s t :=
  packedSound cert bytes W ((holds_iff plan _ _).mp sat)

/-- The tiled reference evaluation needs only the tile lengths from each
group. The pin permutation and dispatch coverage are proved internally. -/
theorem tiled_sound (cert : Certificate C)
    (tiles : ChipGroup → List Nat)
    (covers : ∀ g ∈ C.groups.toList, (tiles g).sum = g.invocations)
    (bytes : HashBased.Bytes 200) (W : Witness C.numWords)
    (sat : Holds (C := C) (fun g h => tiled g (tiles g) (covers g h))
      (Public.packFor cert.publicSize bytes) W) :
    ∃ (s : RecoveryJoinSplit.Statement) (t : RecoveryJoinSplit.Transfer),
      extract cert bytes W = some (s, t) ∧ s.encode = bytes ∧
      RecoveryJoinSplit.opens RecoveryJoinSplit.Orchard.parameters s t :=
  sound cert (fun g h => tiled g (tiles g) (covers g h)) bytes W sat

end Ironwood.Recovery.Batched
