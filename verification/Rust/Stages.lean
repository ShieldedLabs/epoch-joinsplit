import Rust.LinkBatch

/-! Invert the production stage driver. The same middle encoder is
used to bind the second word and to verify its opening. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Stage
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128
open EntryCodec (Live)
open Ironwood.Boundary
open Draw (bind_eq_ok)
set_option maxHeartbeats 980000
set_option maxRecDepth 6500

theorem driver {f : Channel.Table} {key : outer.Key} (config : Configured key)
    {r last : codec.WireReader} {c after : Live} {e : outer.protocol.VerifiedEntry}
    {target : F128} {out : outer.claim.Deferred} {word : Values}
    (run : outer.protocol.Key.verify_stages (Framing.keyOracle f) key r c e target =
      ok (.Ok (out,word),last,after)) :
    ∃ a b z d e₁ d₁ r₁ c₁ e₂ d₂ r₂ c₂,
      key.encoders.index_usize 0#usize = ok a ∧
      key.encoders.index_usize 1#usize = ok b ∧
      key.encoders.index_usize 2#usize = ok z ∧
      Prepared Outer.First.schedule 4 Commitment.LaneCodec.first a ∧
      Prepared Outer.Second.schedule 4 Commitment.LaneCodec.second b ∧
      Prepared Outer.Third.schedule 8 Commitment.LaneCodec.third z ∧
      outer.claim.Deferred.new target = ok d ∧
      outer.protocol.Deferred.transition (Framing.keyOracle f) d r c a b e =
        ok (.Ok e₁,d₁,r₁,c₁) ∧
      outer.protocol.Deferred.transition (Framing.keyOracle f) d₁ r₁ c₁ b z e₁ =
        ok (.Ok e₂,d₂,r₂,c₂) ∧
      outer.protocol.Deferred.disclose (Framing.keyOracle f) d₂ r₂ c₂ z e₂ =
        ok (.Ok word,out,last,after) := by
  unfold outer.protocol.Key.verify_stages at run
  obtain ⟨d,new,run⟩ := bind_eq_ok run
  obtain ⟨a,ha,run⟩ := bind_eq_ok run
  obtain ⟨b,hb,run⟩ := bind_eq_ok run
  obtain ⟨z,hz,run⟩ := bind_eq_ok run
  obtain ⟨⟨res,d₁,r₁,c₁⟩,first,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp [core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨⟨res,d₂,r₂,c₂⟩,second,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  obtain ⟨⟨res,_,_,_⟩,third,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  obtain ⟨rfl,rfl,rfl,rfl⟩ := run
  exact ⟨a,b,z,d,_,d₁,r₁,c₁,_,d₂,r₂,c₂,ha,hb,hz,
    by simpa only [show (0#usize).val = 0 by rfl,atIndex] using config 0#usize (by decide) a ha,by simpa only [show (1#usize).val = 1 by rfl,atIndex] using config 1#usize (by decide) b hb,
    by simpa only [show (2#usize).val = 2 by rfl,atIndex] using config 2#usize (by decide) z hz,new,first,second,third⟩

open outer.claim outer.protocol in
theorem transition {f : Channel.Table} {code next : outer.encoder.Encoder}
    {d updated : Deferred} {r last : codec.WireReader} {c out : Live} {e entry : VerifiedEntry}
    (run : outer.protocol.Deferred.transition (Framing.keyOracle f) d r c code next e =
      ok (.Ok entry,updated,last,out)) :
    ∃ reduced start live pending root r₁ ys r₂ after folds ids values mid ch count weights,
      outer.protocol.Deferred.reduce (Framing.keyOracle f) d r c code.shape e.anchors =
        ok (.Ok (),reduced,start,live,pending) ∧
      codec.WireReader.read_digest start = ok (.Ok root,r₁) ∧
      outer.exchange.take_fields r₁ next.shape.anchors = ok (.Ok ys,r₂) ∧
      VerifiedEntry.bind (Framing.keyOracle f) root ys live next.shape = ok (.Ok entry,after) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F128)
        reduced.folds ⟨d.folds.len⟩ = ok folds ∧
      verify_open_stage (Framing.keyOracle f) r₂ after code e.root folds none =
        ok (.Ok (ids,values),mid,ch) ∧
      pending.len + ids.len = ok count ∧
      outer.exchange.read_and_draw_bounded (First.methods f) mid ch 13#u32 count
        4#usize 4294967296#u64 = ok (.Ok weights,last,out) ∧
      reduced.combine pending ids values.deref weights = ok updated := by
  unfold outer.protocol.Deferred.transition at run
  obtain ⟨⟨res,reduced,start,live,pending⟩,fold,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp [core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨⟨res,r₁⟩,read,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  obtain ⟨⟨res,r₂⟩,take,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  obtain ⟨⟨res,after⟩,bind,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  obtain ⟨folds,slice,run⟩ := bind_eq_ok run
  obtain ⟨⟨res,mid,ch⟩,opened,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  rename_i pair
  obtain ⟨ids,values⟩ := pair
  obtain ⟨count,size,run⟩ := bind_eq_ok run
  obtain ⟨bound,shift,run⟩ := bind_eq_ok run
  have eq : bound = 4294967296#u64 :=
    (Result.ok_injective shift).symm
  subst bound
  obtain ⟨⟨res,_,_⟩,draw,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  obtain ⟨val,mixed,run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  rw [outer.LINK_BITS] at draw
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fold,read,take,bind,slice,opened,size,draw,mixed⟩

open outer.claim outer.protocol in
theorem disclosure {f : Channel.Table} {code : outer.encoder.Encoder}
    {d out : Deferred} {r last : codec.WireReader} {c after : Live} {e : VerifiedEntry}
    {word : Values}
    (run : outer.protocol.Deferred.disclose (Framing.keyOracle f) d r c code e =
      ok (.Ok word,out,last,after)) :
    ∃ start live pending len tail mid ch folds ids values,
      outer.protocol.Deferred.reduce (Framing.keyOracle f) d r c code.shape e.anchors =
        ok (.Ok (),out,start,live,pending) ∧
      128#usize - pending.len = ok len ∧
      outer.exchange.read_and_observe_fields (First.methods f) start live len = ok (.Ok tail,mid,ch) ∧
      outer.terminal.reconstruct pending.deref tail.deref = ok (.Ok word) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F128)
        out.folds ⟨d.folds.len⟩ = ok folds ∧
      verify_open_stage (Framing.keyOracle f) mid ch code e.root folds (some word.deref) =
        ok (.Ok (ids,values),last,after) := by
  unfold outer.protocol.Deferred.disclose at run
  obtain ⟨⟨res,reduced,start,live,pending⟩,fold,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp [core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨len,size,run⟩ := bind_eq_ok run
  rw [outer.TERMINAL] at size
  obtain ⟨⟨res,mid,ch⟩,read,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  obtain ⟨res,solve,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp at run
  obtain ⟨folds,slice,run⟩ := bind_eq_ok run
  obtain ⟨⟨res,_,_⟩,opened,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  rename_i pair
  simp at run
  obtain ⟨rfl,rfl,rfl,rfl⟩ := run
  exact ⟨_,_,_,_,_,_,_,_,pair.1,pair.2,fold,size,read,solve,slice,opened⟩

end Ironwood.Verifier.Rust.Stage
