import Rust.CopyBatches

/-! Flatten the per-slot sums only in the specification. Rust traverses
the shared array of batch IDs once per slot without allocating pairs. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Copy
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.r1cs.copy_walk
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400

def Checked (allowed : Range) (uses : ColumnUses) :=
  ∀ slot ∈ uses.slots.val, ∃ ids,
    uses.by_program.val[slot.program.val]? = some ids ∧
    Checks allowed slot uses.unit uses.batches.val ids.val

def slotSum (uses : ColumnUses) (g : Weight) (slot : ColumnSlot) :=
  match uses.by_program.val[slot.program.val]? with
  | some ids =>
    (ids.val.map (costs g slot uses.unit uses.batches.val)).sum
  | none => 0

def total (uses : ColumnUses) (g : Weight) :=
  (uses.slots.val.map (slotSum uses g)).sum

variable {T S : Type} {allowed : Range} {g : Weight} {R : T → F128 → Prop}
    {f : Visit T S} {step : S}

theorem fold (act : Action f step R allowed g) {uses : ColumnUses} (checked : Checked allowed uses)
    {init : T} (start : R init 0) :
    ColumnUses.fold f uses init step ⦃ t => R t (total uses g) ⦄ := by
  unfold ColumnUses.fold ColumnUses.fold_loop0
  apply loop.spec_decr_nat (fun s => uses.slots.val.length - s.2.val)
    (fun s => s.2.val ≤ uses.slots.val.length ∧
      R s.1 (((uses.slots.val.take s.2.val).map (slotSum uses g)).sum))
  · rintro ⟨a,i⟩ ⟨le,data⟩
    dsimp only at le data
    simp only [ColumnUses.fold_loop0.body]
    split
    · step as ⟨slot,hslot⟩
      have lt : i.val < uses.slots.val.length := by scalar_tac
      obtain ⟨ids,hids,all⟩ := checked slot (hslot ▸ List.getElem_mem lt)
      obtain ⟨si,ei⟩ := List.getElem?_eq_some_iff.mp hids
      have ix := extend slot.program
      simp only [lift,bind_ok]
      step as ⟨batchIds,hbatch⟩
      have list : batchIds = ids := by simpa only [hbatch,ix] using ei
      rw [list]
      apply spec_bind (batches act slot uses.unit _ ids all data)
      intro u hu
      step as ⟨j,hj⟩
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [hj,List.take_add_one,List.getElem?_eq_getElem lt,← hslot]
      simp only [Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.sum_append,
        List.sum_singleton]
      simpa only [slotSum,hids] using hu
    · rw [spec_ok]
      rw [show i.val = uses.slots.val.length by scalar_tac,List.take_length] at data
      exact data
  · exact ⟨by scalar_tac,by simpa using start⟩

end Ironwood.Verifier.Rust.Native.Copy
