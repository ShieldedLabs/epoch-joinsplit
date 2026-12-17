import Rust.FoldRound
import Rust.Schedule

/-! Relate the loop's increasing index to the decreasing dimension
of the game. Each successful iteration uses one checked descriptor. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary
open EntryCodec (Live)
open DriftLab Folding
open Draw (bind_eq_ok post)
set_option maxHeartbeats 930000
set_option maxRecDepth 5800

abbrev runLoop (f : Channel.Table) (g : outer.Stage) (dim : Usize)
    (d : Deferred) (r : codec.WireReader) (c : Live) (a : Buffer) (i : Usize) :=
  outer.protocol.Deferred.reduce_loop (Framing.keyOracle f) d r c
    g.anchors g.fresh g.fold_bits a dim i

variable {code : outer.encoder.Encoder} {s : Outer.Schedule} {k : ℕ}
    {fmt : Commitment.Layout (Binary.Cube s.shape.depth Inner.GF128)}
    (p : Stage.Descriptor code s k fmt)
    {f : Channel.Table} {dim i : Usize} {d out : Deferred} {r reader : codec.WireReader}
    {c after : Live} {a next : Buffer}

theorem stop {g : outer.Stage} (endAt : i.val = g.fresh.val.length) :
    runLoop f g dim d r c a i = ok (.Ok (),d,r,c,a) := by
  unfold runLoop outer.protocol.Deferred.reduce_loop loop
  simp only [outer.protocol.Deferred.reduce_loop.body]
  rw [ite_eq_right (by scalar_tac)]
  simp

include p in
theorem iteration {n : ℕ} (left : i.val + (n+1) = s.shape.depth)
    (size : dim.val = s.shape.m + s.shape.depth)
    (run : runLoop f code.shape dim d r c a i = ok (.Ok (),out,reader,after,next)) :
    ∃ cfg y u t b j, Parameters cfg s.shape n ∧ j.val = i.val + 1 ∧
      outer.protocol.Deferred.fold_round (Framing.keyOracle f) d r c cfg a = ok (.Ok (),y,u,t,b) ∧
      runLoop f code.shape dim y u t b j = ok (.Ok (),out,reader,after,next) := by
  have depth := p.depth
  have bound : i.val < code.shape.fresh.val.length := by omega
  unfold runLoop outer.protocol.Deferred.reduce_loop loop at run
  simp only [outer.protocol.Deferred.reduce_loop.body] at run
  rw [ite_eq_left (by scalar_tac)] at run
  obtain ⟨flow,run,finish⟩ := bind_eq_ok run
  obtain ⟨count,idx,run⟩ := bind_eq_ok run
  obtain ⟨m,sub,run⟩ := bind_eq_ok run
  obtain ⟨l,rem,run⟩ := bind_eq_ok run
  obtain ⟨j,inc,run⟩ := bind_eq_ok run
  obtain ⟨⟨res,y,u,t,b⟩,step,run⟩ := bind_eq_ok run
  cases res
  case Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    subst flow
    cases Result.ok_injective finish
  simp [core.result.Result.Insts.CoreOpsTry.branch] at run
  subst flow
  have hj : j.val = i.val + 1 := by
    have h := UScalar.add_equiv i 1#usize
    rw [inc] at h
    exact h.2.1
  refine ⟨_,_,_,_,_,_,?_,hj,step,finish⟩
  refine ⟨p.anchors,p.foldBits,?_,?_,?_⟩
  · have get := post idx (Slice.index_usize_spec code.shape.fresh i bound)
    have h := congrArg (fun xs => xs[i.val]?) p.fresh
    simp only [List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some,List.getElem?_ofFn,
      dite_eq_left (show i.val < s.shape.depth by omega),Option.some.injEq] at h
    rw [get,h,show s.shape.depth-1-i.val = n by omega]
  · have h := UScalar.sub_equiv dim 1#usize
    have g := UScalar.sub_equiv m i
    rw [sub] at h
    rw [rem] at g
    have := h.2.1
    have := g.2.1
    scalar_tac
  · simp only [decide_eq_decide]
    scalar_tac

end Ironwood.Verifier.Rust.Fold
