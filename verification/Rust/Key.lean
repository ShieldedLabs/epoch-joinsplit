import Rust.Schedule
import Rust.First

/-! The production key uses exactly the three checked encoder constructors.
The domain seed and circuit are held by the enclosing RecoveryKey. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Stage
open Aeneas Aeneas.Std WP
open epoch_joinsplit Ironwood.Outer
open Ironwood.Boundary Simulator.Flow
set_option maxHeartbeats 750000

def atIndex : ℕ → outer.encoder.Encoder → Prop
  | 0 => Prepared Outer.First.schedule 4 Commitment.LaneCodec.first
  | 1 => Prepared Second.schedule 4 Commitment.LaneCodec.second
  | 2 => Prepared Third.schedule 8 Commitment.LaneCodec.third
  | _ => fun _ => False

def Configured (k : outer.Key) : Prop :=
  ∀ (i : Usize), i.val < 3 → ∀ e, k.encoders.index_usize i = .ok e → atIndex i.val e

open outer.Key.new.closure.Insts in
private theorem make (i : Usize) (hi : i.val < (3#usize).val) :
    CoreOpsFunctionFnMutTupleUsizeEncoder.call_mut () i
      ⦃ r => atIndex i.val r.1 ∧ r.2 = () ⦄ := by
  change i.val < 3 at hi
  let j : Fin 3 := ⟨i.val,hi⟩
  have ready : outer.encoder.Encoder.new (tag j) (shapeAt j) ⦃ atIndex j.val ⦄ := by
    generalize j = z
    fin_cases z
    · exact first
    · exact second
    · exact third
  unfold CoreOpsFunctionFnMutTupleUsizeEncoder.call_mut
  have cast : UScalar.cast .U16 i = tag j := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    exact (Nat.mod_eq_of_lt (by change i.val < 65536; omega))
  rw [cast]
  simp only [lift,bind_ok]
  apply spec_bind (Array.index_usize_spec outer.STAGES i (by rw [Array.length,Array.property]; exact hi))
  rintro _ rfl
  apply spec_bind ready
  intro e p
  exact (spec_ok _).mpr ⟨p,trivial⟩

theorem key (masks : outer.layout.MaskSchedule) :
    outer.Key.new masks ⦃ k => k.masks = masks ∧ Configured k ⦄ := by
  unfold outer.Key.new
  apply spec_bind (core.array.from_fn.spec 3#usize
    outer.Key.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeEncoder ()
    (fun _ g => g = ()) atIndex rfl (by rintro i _ hi rfl; exact make i hi))
  intro a all
  apply (spec_ok _).mpr
  refine ⟨rfl,?_⟩
  intro i bound e read
  change a.index_usize i = .ok e at read
  have hi : i.val < a.val.length := by
    rw [Array.property]
    exact bound
  have he := Draw.post read (Array.index_usize_spec a i hi)
  exact he.symm ▸ all i.val hi

theorem Configured.entry {k : outer.Key} (config : Configured k) : First.Parameters k := by
  intro e read
  have p : Prepared Outer.First.schedule 4 Commitment.LaneCodec.first e :=
    by simpa only [show (0#usize).val = 0 by rfl, atIndex] using config 0#usize (by decide) e read
  exact ⟨UScalar.eq_of_val_eq p.1.anchors,p.1.dimension,p.1.depth⟩

end Ironwood.Verifier.Rust.Stage
