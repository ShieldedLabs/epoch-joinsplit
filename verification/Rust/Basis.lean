import Rust.Evaluation

/-! The tail of the basis holds the current normalized values at the
remaining binary generators. Updating it preserves the generator indices. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Basis
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.outer.encoder.domain epoch_joinsplit.field.gf128
open Ironwood.Inner Ironwood.Verifier.Arithmetic
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def atBit (d bit : ℕ) := Subspace.value d (evalWord (2^bit))

def Tail (d start : ℕ) (v : Slice U64) :=
  ∀ i (hi : i < v.val.length), word v.val[i] = atBit d (start+i)

private theorem next (x : U64) : advance.next x ⦃ y => word y = Subspace.next (word x) ⦄ := by
  unfold advance.next
  step with mul_eq
  rw [word,UScalar.val_xor,eval_xor]
  exact congrArg (· + word x) i_post

private def update (scale x : U64) := do
  let z ← advance.next x
  gf64_mul z scale

private theorem step_eq (scale x : U64) :
    update scale x ⦃ y => word y = Subspace.next (word x) * word scale ⦄ := by
  unfold update
  apply spec_bind (next x)
  intro z eq
  rw [← eq]
  exact mul_eq z scale

theorem advance_eq {d : ℕ} (small : d+1 < 64) (v : Slice U64)
    (nonempty : 0 < v.val.length) (input : Tail d (d+1) v) :
    advance v ⦃ w => w.val.length = v.val.length ∧ Tail (d+1) (d+1) w ⦄ := by
  unfold advance
  step as ⟨x,hx⟩
  apply spec_bind (next x)
  intro z hz
  have first : word z = Subspace.next (atBit d (d+1)) := by
    rw [hz,hx,input]
  have nz : word z ≠ 0 := first ▸ Subspace.next_ne small
  apply spec_bind (inv64 z)
  intro opt inv
  rw [ite_eq_right nz] at inv
  cases opt with
  | none => contradiction
  | some scale =>
    have hscale : word scale = (Subspace.next (atBit d (d+1)))⁻¹ :=
      (Option.some.inj inv).trans (congrArg Inv.inv first)
    simp [core.option.Option.unwrap,ofOption,core.slice.Slice.iter_mut,advance_loop]
    let it : core.slice.iter.IterMut U64 := {slice := v}
    apply spec_bind (core.slice.iter.IterMut.loop_updateBody.spec (update scale)
      (fun i _ y => word y = atBit (d+1) (d+1+i)) (advance_loop.body scale) it rfl
      (by
        intro i hi
        apply spec_mono (step_eq scale _)
        intro y eq
        have data : word it.slice.val[i]! = atBit d (d+1+i) := by
          rw [getElem!_pos it.slice.val i hi]; exact input _ hi
        rw [eq,data,hscale]
        exact (Subspace.recurrence (by omega : d < 64) _).symm)
      (by
        intro iter back
        unfold advance_loop.body core.slice.iter.IterMut.updateBody update
        fcongr 1
        funext ⟨o,rest,fn⟩
        cases o with
        | none => rfl
        | some x => exact (Aeneas.Std.bind_assoc (advance.next x) (fun i => gf64_mul i scale) _).symm))
    rintro result ⟨len,post⟩
    rw [spec_ok]
    refine ⟨len,?_⟩
    intro i hi
    have inRange : i < it.slice.length := by rw [← len]; exact hi
    simpa only [getElem!_pos result.slice.val i hi] using post i inRange

end Ironwood.Verifier.Rust.Native.Basis
