import Rust.Relocate

/-! A slot contributes one term per batch of its program. The batch
index is a list of IDs, so its order and multiplicities are explicit. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Copy
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.r1cs.copy_walk
set_option maxHeartbeats 1000000
set_option maxRecDepth 5200

abbrev Weight := ℕ → ℕ → F128
abbrev Range := ℕ → ℕ → Prop
abbrev Visit (T S : Type) := core.ops.function.Fn S (T × Usize × Usize) T

def Checks (allowed : Range) (slot : ColumnSlot) (whole : ℕ) (unit : Bool)
    (batches : List Batch) (ids : List U32) : Prop :=
  ∀ id ∈ ids, ∃ b, batches[id.val]? = some b ∧ Valid slot whole unit b ∧
    allowed (port slot whole b) (word slot unit b)

def costs (g : Weight) (slot : ColumnSlot) (whole : ℕ) (unit : Bool)
    (batches : List Batch) (id : U32) :=
  match batches[id.val]? with
  | some b => g (port slot whole b) (word slot unit b)
  | none => 0

variable {T S : Type} {allowed : Range} {g : Weight} {R : T → F128 → Prop}
    {f : Visit T S} {step : S}

def Action (f : Visit T S) (step : S) (R : T → F128 → Prop) (allowed : Range) (g : Weight) :=
  ∀ (p m : Usize), allowed p.val m.val → ∀ t z, R t z →
    f.call step (t,p,m) ⦃ r => R r (z + g p.val m.val) ⦄

theorem batches (act : Action f step R allowed g) (slot : ColumnSlot) (whole : Usize)
    (unit : Bool) (v : alloc.vec.Vec Batch) (ids : alloc.vec.Vec U32)
    (checked : Checks allowed slot whole.val unit v.val ids.val)
    {init : T} {z : F128} (start : R init z) :
    ColumnUses.fold_loop0_loop0 f v unit init step slot.program slot.op slot.address whole ids 0#usize
      ⦃ t => R t (z + (ids.val.map (costs g slot whole.val unit v.val)).sum) ⦄ := by
  let cost := costs g slot whole.val unit v.val
  unfold ColumnUses.fold_loop0_loop0
  apply loop.spec_decr_nat (fun s => ids.val.length - s.2.val)
    (fun s => s.2.val ≤ ids.val.length ∧
      R s.1 (z + ((ids.val.take s.2.val).map cost).sum))
  · rintro ⟨a,j⟩ ⟨le,data⟩
    dsimp only at le data
    simp only [ColumnUses.fold_loop0_loop0.body]
    split
    · step as ⟨id,hid⟩
      have lt : j.val < ids.val.length := by scalar_tac
      obtain ⟨b,hb,valid,bounds⟩ := checked id (hid ▸ List.getElem_mem lt)
      obtain ⟨small,eq⟩ := List.getElem?_eq_some_iff.mp hb
      have ix := extend id
      simp only [lift,bind_ok]
      step as ⟨t,ht⟩
      have same : t = b := by simpa only [ht,ix] using eq
      clear ht
      subst t
      apply spec_bind (location slot whole unit b valid)
      rintro ⟨p,m⟩ ⟨hp,hm⟩
      dsimp only at hp hm
      apply spec_bind (act p m (by rw [hp,hm]; exact bounds) a _ data)
      intro u hu
      step as ⟨k,hk⟩
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [hk,List.take_add_one,List.getElem?_eq_getElem lt,← hid]
      have val : cost id = g p.val m.val := by simp [cost,costs,hb,hp,hm]
      simpa only [Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.sum_append,
        List.sum_singleton,val,add_assoc] using hu
    · rw [spec_ok]
      rw [show j.val = ids.val.length by scalar_tac,List.take_length] at data
      exact data
  · exact ⟨by scalar_tac,by simpa using start⟩

end Ironwood.Verifier.Rust.Native.Copy
