import Rust.Ordered
import Rust.Opening

/-! Invert the successful branch of the translated opening. The check on
the vector length precedes both branches. Only a nonterminal stage reads
the claimed values from the proof. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Stage
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.codec epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary
open EntryCodec (Live)
open Draw (bind_eq_ok)
open Framing (keyOracle)
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

abbrev Indices := alloc.vec.Vec Usize
abbrev Values := alloc.vec.Vec F128

variable (f : Channel.Table) (code : outer.encoder.Encoder) (root : Wire.Digest)
    (folds : Slice F128)

def Opened (ids : Indices) (ys : Values) (r last : WireReader) (c out : Live) : Prop :=
  ∃ width stride k lanes mid after siblings calls,
    code.shape.width = ok width ∧
    width - 1#usize = ok stride ∧ stride * code.shape.queries = ok k ∧
    outer.exchange.read_and_observe_fields (First.methods f) r c k = ok (.Ok lanes,mid,after) ∧
    outer.opening.authenticate (keyOracle f) mid after.oracle code.id code.shape.log_n folds
      ids.deref ys.deref lanes.deref root = ok (some siblings,last,calls) ∧
    OracleChannel.observe_digests (keyOracle f) {after with oracle := calls} siblings = ok out

theorem calls {r c last out} {ids : Indices} {ys : Values} (terminal : Option (Slice F128))
    (run : outer.protocol.verify_open_stage (keyOracle f) r c code root folds terminal =
      ok (.Ok (ids,ys),last,out)) :
    ids.val.length = code.shape.queries.val ∧
    ∃ next live,
      outer.exchange.read_and_verify_positions (keyOracle f) r c code.shape =
        ok (.Ok ids,next,live) ∧
      match terminal with
      | none => ∃ mid after,
          outer.exchange.read_and_observe_fields (First.methods f) next live code.shape.queries =
            ok (.Ok ys,mid,after) ∧ Opened f code root folds ids ys mid last after out
      | some h => code.domain.terminal_values h ids.deref = ok ys ∧
          Opened f code root folds ids ys next last live out := by
  unfold outer.protocol.verify_open_stage at run
  obtain ⟨⟨res,next,live⟩,query,run⟩ := bind_eq_ok run
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    split at run
    swap
    · cases Result.ok_injective run
    rename_i size
    obtain ⟨b,_,run⟩ := bind_eq_ok run
    cases b
    · cases Result.ok_injective run
    cases terminal
    case' none =>
      obtain ⟨⟨res,mid,after⟩,values,run⟩ := bind_eq_ok run
      cases res
      case Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      simp at run
    case' some h =>
      obtain ⟨y,values,run⟩ := bind_eq_ok run
    all_goals
      obtain ⟨width,hw,run⟩ := bind_eq_ok run
      obtain ⟨stride,hs,run⟩ := bind_eq_ok run
      obtain ⟨k,hk,run⟩ := bind_eq_ok run
      obtain ⟨⟨res,reader,channel⟩,read,run⟩ := bind_eq_ok run
      cases res with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok lanes =>
        simp at run
        obtain ⟨⟨opt,fin,log⟩,auth,run⟩ := bind_eq_ok run
        cases opt with
        | none => simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | some ss =>
          simp [core.option.Option.ok_or] at run
          obtain ⟨done,observe,run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          refine ⟨size,_,_,query,?_⟩
          first
          | refine ⟨_,_,values,?_⟩
          | refine ⟨values,?_⟩
          exact ⟨_,_,_,_,_,_,_,_,hw,hs,hk,read,auth,observe⟩

end Ironwood.Verifier.Rust.Stage
