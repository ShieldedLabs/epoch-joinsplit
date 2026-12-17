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
  ∀ slot ∈ uses.slots.val, ∃ p ids,
    uses.walk.programs.val[slot.program.val]? = some p ∧
    uses.index.by_program.val[slot.program.val]? = some ids ∧
    Checks allowed slot p.whole.val uses.unit uses.walk.batches.val ids.val

def slotSum (uses : ColumnUses) (g : Weight) (slot : ColumnSlot) :=
  match uses.walk.programs.val[slot.program.val]?, uses.index.by_program.val[slot.program.val]? with
  | some p, some ids =>
    (ids.val.map (costs g slot p.whole.val uses.unit uses.walk.batches.val)).sum
  | _,_ => 0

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
      obtain ⟨p,ids,hp,hids,all⟩ := checked slot (hslot ▸ List.getElem_mem lt)
      obtain ⟨sp,eq⟩ := List.getElem?_eq_some_iff.mp hp
      obtain ⟨si,ei⟩ := List.getElem?_eq_some_iff.mp hids
      have ix := extend slot.program
      simp only [lift,bind_ok]
      step as ⟨prog,hprog⟩
      step as ⟨batchIds,hbatch⟩
      have same : prog = p := by simpa only [hprog,ix] using eq
      have list : batchIds = ids := by simpa only [hbatch,ix] using ei
      rw [same,list]
      apply spec_bind (batches act slot p.whole uses.unit _ ids all data)
      intro u hu
      step as ⟨j,hj⟩
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [hj,List.take_add_one,List.getElem?_eq_getElem lt,← hslot]
      simp only [Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.sum_append,
        List.sum_singleton]
      simpa only [slotSum,hp,hids] using hu
    · rw [spec_ok]
      rw [show i.val = uses.slots.val.length by scalar_tac,List.take_length] at data
      exact data
  · exact ⟨by scalar_tac,by simpa using start⟩

end Ironwood.Verifier.Rust.Native.Copy
