import Rust.InnerDraw

/-! The scalar verifier trait defaults return exactly coordinate zero.
For a filtered call the Rust predicate holds on that very coordinate. -/
noncomputable section
namespace Ironwood.Verifier.Rust.InnerDraw
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary Simulator Simulator.Flow
open Ironwood.Security (Digest)
open EntryCodec (Live)
open First (methods)
open Draw (bind_eq_ok post)
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable (f : Channel.Table) {cv : Digest} {c mid after : Live} (clean : Clean cv c)
    {xs : Slice F128} (obs : (methods f).observe_slice c xs = ok mid)
    {n : U64} {i : UInt16} (eq : n.val = i.toNat)

abbrev avoid := epoch_joinsplit.inner.replay.verify_rounds.closure.Insts.CoreOpsFunctionFnTupleF128Bool
  (methods f)

theorem avoid_eq (x y : F128) : (avoid f).call y x = ok (decide (x ≠ y)) := by
  change core.cmp.PartialEq.ne.trait_default F128.Insts.CoreCmpPartialEqF128 x y = _
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,Native.compare_eq]

private theorem single {m : ℕ} (one : m = 1) (ys : Fin m → F128) :
    List.ofFn ys = [ys ⟨0,by rw [one]; decide⟩] := by
  subst m
  rfl

include clean obs eq in
theorem filtered (stage : Stage) (one : stage.count = 1)
    (space : (Channel.absorb f (Channel.empty cv) (Entry.fields xs.val)).pending.length ≤ 56)
    {A : Type} {pred : core.ops.function.Fn A F128 Bool} {a : A} {x : F128}
    (run : (methods f).verify_and_sample_filtered pred mid n (width stage) a = ok (.Ok x,after)) :
    pred.call a x = ok true ∧ ∃ (d : Digest) (ys : Fin stage.count → F128), x = ys ⟨0,by rw [one]; decide⟩ ∧ Clean d after ∧
      Replays f stage cv c xs.val i d after ys := by
  change VerifierChannel.verify_and_sample_filtered.default (methods f) pred mid n _ a = _ at run
  unfold VerifierChannel.verify_and_sample_filtered.default at run
  obtain ⟨⟨r,ch⟩,trial,run⟩ := bind_eq_ok run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok v =>
    have sz : fields stage = 1#usize := UScalar.eq_of_val_eq ((size stage).trans one)
    rw [← sz] at trial
    obtain ⟨d,ys,hv,accepted,kept,replay⟩ := send f stage clean obs space eq trial
    rw [single one] at hv
    simp [core.result.Result.Insts.CoreOpsTry.branch,alloc.vec.Vec.index_usize,hv] at run
    obtain ⟨hx,ha⟩ := run
    rw [← hx,← ha]
    refine ⟨?_,d,ys,rfl,kept,replay⟩
    change (do let z ← Slice.index_usize v.deref 0#usize
               pred.call a z) = _ at accepted
    simpa [Slice.index_usize,hv,alloc.vec.Vec.deref] using accepted

include clean obs eq in
theorem frob (j : ℕ) (short : xs.val.length ≤ 3) {x : F128}
    (run : (methods f).verify_and_sample mid n 4#u32 = ok (.Ok x,after)) :
    ∃ (d : Digest) (ys : Fin 1 → F128), x = ys 0 ∧ Clean d after ∧
      Replays f (.frob j) cv c xs.val i d after ys := by
  change VerifierChannel.verify_and_sample.default (methods f) mid n _ = _ at run
  simp only [VerifierChannel.verify_and_sample.default,unfiltered,bind_ok] at run
  obtain ⟨⟨r,ch⟩,trial,run⟩ := bind_eq_ok run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok v =>
    obtain ⟨d,ys,hv,_,kept,replay⟩ := send f (.frob j) clean obs (room f cv _ short) eq trial
    rw [single (m := (Stage.frob j).count) rfl ys] at hv
    simp [core.result.Result.Insts.CoreOpsTry.branch,alloc.vec.Vec.index_usize,hv] at run
    obtain ⟨hx,ha⟩ := run
    rw [← hx,← ha]
    exact ⟨d,ys,rfl,kept,replay⟩

include clean obs eq in
theorem mix (short : xs.val.length ≤ 3) {v : alloc.vec.Vec F128}
    (run : (methods f).verify_and_sample_vec mid n 4#u32 3#usize = ok (.Ok v,after)) :
    ∃ (d : Digest) (ys : Fin 3 → F128), v.val = List.ofFn ys ∧ Clean d after ∧
      Replays f .mix cv c xs.val i d after ys := by
  change VerifierChannel.verify_and_sample_vec.default (methods f) _ _ _ _ = _ at run
  simp only [VerifierChannel.verify_and_sample_vec.default,unfiltered,bind_ok] at run
  obtain ⟨d,ys,hv,_,kept,replay⟩ := send f .mix clean obs (room f cv _ short) eq run
  exact ⟨d,ys,hv,kept,replay⟩

end Ironwood.Verifier.Rust.InnerDraw
