import Rust.FoldTranscript

/-! Invert a successful production round. Both branches execute the
same arithmetic. The last round appends fresh equations to the exit
buffer, the others retire them with the remaining weights. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary
open EntryCodec (Live)
open Anchors (Values)
open Draw (bind_eq_ok)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

abbrev Buffer := alloc.vec.Vec outer.probes.Evaluation

def Updates (last : Bool) (d : Deferred) (a : Buffer)
    (header : Values) (points : alloc.vec.Vec Values) (answers coins : Values)
    (out : Deferred) (next : Buffer) :=
  ∃ r slopes projected lo hi t folds fresh,
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) coins 0#usize = ok r ∧
    r ≠ 1 ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F128)
      header ⟨2#usize⟩ = ok slopes ∧
    outer.probes.project_evaluations a.slice r slopes = ok projected ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) header 0#usize = ok lo ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) header 1#usize = ok hi ∧
    sumcheck.evaluate_linear_round d.target lo hi r = ok t ∧
    alloc.vec.Vec.push d.folds r = ok folds ∧
    outer.probes.fresh points answers.deref r = ok fresh ∧
    let step := { d with target := t, folds := folds }
    if last then out = step ∧
      ∃ rest, alloc.vec.Vec.append alloc.alloc.Global ⟨projected⟩ fresh = ok (next,rest)
    else next.slice = projected ∧ ∃ weights,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F128)
        coins ⟨1#usize⟩ = ok weights ∧ step.mix fresh weights = ok out

theorem calls (f : Channel.Table) (s : outer.protocol.FoldRound)
    {d out : Deferred} {r reader : codec.WireReader} {c after : Live} {a next : Buffer}
    (run : outer.protocol.Deferred.fold_round (Framing.keyOracle f) d r c s a =
      ok (.Ok (),out,reader,after,next)) :
    ∃ head width k header points answers coins r₁ r₂ c₁ c₂ c₃,
      2#usize + s.anchors = ok head ∧
      outer.exchange.read_and_observe_fields (First.methods f) r c head = ok (.Ok header,r₁,c₁) ∧
      outer.exchange.sample_points (First.methods f) c₁ s.probes s.dim = ok (.Ok points,c₂) ∧
      2#usize * s.probes = ok width ∧
      outer.exchange.read_and_observe_fields (First.methods f) r₁ c₂ width = ok (.Ok answers,r₂,c₃) ∧
      (if s.last then ok 1#usize else 1#usize + s.probes) = ok k ∧
      outer.exchange.read_fold_coins (First.methods f) r₂ c₃ s.bits k = ok (.Ok coins,reader,after) ∧
      Updates s.last d a header points answers coins out next := by
  unfold outer.protocol.Deferred.fold_round at run
  obtain ⟨head,add,run⟩ := bind_eq_ok run
  obtain ⟨⟨res,r₁,c₁⟩,read,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp [core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨⟨res,c₂⟩,ask,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  obtain ⟨width,mul,run⟩ := bind_eq_ok run
  obtain ⟨⟨res,r₂,c₃⟩,reply,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  cases last : s.last
  case' false =>
    simp only [last,Bool.false_eq_true,ite_false] at run
    obtain ⟨k,amount,run⟩ := bind_eq_ok run
  case' true =>
    simp only [last,ite_true] at run
    have amount : ok 1#usize = ok 1#usize := rfl
  all_goals
    obtain ⟨⟨res,rr,cc⟩,draw,run⟩ := bind_eq_ok run
    cases res
    case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    simp [F128.ONE,Native.compare_eq,lift,alloc.vec.Vec.deref_mut] at run
    obtain ⟨z,scalar,run⟩ := bind_eq_ok run
    split at run
    · cases Result.ok_injective run
    rename_i ne
    obtain ⟨slopes,get,run⟩ := bind_eq_ok run
    obtain ⟨p,proj,run⟩ := bind_eq_ok run
    obtain ⟨lo,first,run⟩ := bind_eq_ok run
    obtain ⟨hi,second,run⟩ := bind_eq_ok run
    obtain ⟨t,target,run⟩ := bind_eq_ok run
    obtain ⟨folds,push,run⟩ := bind_eq_ok run
    obtain ⟨fresh,make,run⟩ := bind_eq_ok run
    first
    | obtain ⟨⟨b,rest⟩,append,run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,add,read,ask,mul,reply,amount,draw,
        _,_,_,_,_,_,_,_,scalar,ne,get,proj,first,second,target,push,make,rfl,_,append⟩
    | obtain ⟨w,tail,run⟩ := bind_eq_ok run
      obtain ⟨b,mix,run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,add,read,ask,mul,reply,amount,draw,
        _,_,_,_,_,_,_,_,scalar,ne,get,proj,first,second,target,push,make,rfl,_,tail,mix⟩

end Ironwood.Verifier.Rust.Fold
