import Rust.Consumption
import Rust.PublicPairs
import Rust.PadClaim

/-! Invert the translated production driver. The oracle returned by
the Rust call is the one that performed the final authentication. -/
noncomputable section
namespace Ironwood.Verifier.Rust
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 composition.bridge composition.recovery
open Ironwood.Boundary
open Draw (bind_eq_ok)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {T : Type} (ev : CircuitEvaluation T) (key : Key T)

def acceptsCall : Compression.Accepts := fun f x π calls =>
  ∃ (b : Statement.Input) (input : Slice U8) (w : Statement.Words),
    Statement.bytes b = x ∧ EntryCodec.proof input.val = π ∧
    recovery.public_words b = ok w ∧
    key.verify_with_oracle (Framing.keyOracle f) ev w.to_slice input [] = ok (.Ok calls)

theorem verified_calls
    (dims : ev.verifier_dimensions key.circuit = ok (21#usize,17#usize,26#usize))
    {f : Channel.Table} {w : Statement.Words} {input calls}
    (run : key.verify_with_oracle (Framing.keyOracle f) ev w.to_slice input [] = ok (.Ok calls)) :
    ∃ r c frame seeded entry live chals after vc mid out word last final tbl packed linear y,
    begin_with_oracle (Framing.keyOracle f) key.domain 26#usize w.to_slice
      input 21#usize [] = ok (.Ok (r,c,frame)) ∧
    (First.methods f).observe c frame.z = ok seeded ∧
    outer.protocol.Key.bind_first (Framing.keyOracle f) key.outer frame.root frame.answers seeded =
      ok (.Ok entry,live) ∧
    inner.replay.verify_inner_transcript (First.methods f) 21#usize frame.inner
      INNER live = ok (.Ok chals,after) ∧
    verify_crossing (First.methods f) 17#usize key.outer.masks chals
      frame.inner.cts frame.responses frame.mask after = ok (.Ok vc,mid) ∧
    outer.protocol.Key.verify_stages (Framing.keyOracle f) key.outer r mid entry vc.target =
      ok (.Ok (out,word),last,final) ∧
    epoch_joinsplit.eq.eq_table_boolean out.folds.deref = ok tbl ∧
    r1cs.witness.pack_witness_f128 w.to_slice = ok packed ∧
    eval_linear_terminal ev key.circuit key.layout packed.deref vc.batch word.deref tbl.deref =
      ok linear ∧
    out.terminal key.outer.encoders frame.z vc.mask_weights vc.alpha word.deref tbl.deref = ok y ∧
    linear + y = out.target ∧ last.finish = ok (.Ok ()) ∧ final.oracle = calls := by
  rw [Key.verify_with_oracle,dims,bind_ok] at run
  obtain ⟨res,start,run⟩ := bind_eq_ok run
  cases res with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok data =>
    obtain ⟨r,c,frame⟩ := data
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨seeded,scalar,run⟩ := bind_eq_ok run
    obtain ⟨⟨res,live⟩,bound,run⟩ := bind_eq_ok run
    cases res
    case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    simp at run
    obtain ⟨⟨res,after⟩,innerRun,run⟩ := bind_eq_ok run
    cases res
    case Err =>
      simp [core.result.Result.map_err] at run
      obtain ⟨res,err,run⟩ := bind_eq_ok run
      obtain ⟨_,_,eq⟩ := bind_eq_ok err
      simp only [ok.injEq] at eq
      subst res
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    simp at run
    obtain ⟨⟨res,mid⟩,cross,run⟩ := bind_eq_ok run
    cases res
    case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    simp at run
    obtain ⟨⟨res,last,final⟩,stages,run⟩ := bind_eq_ok run
    cases res with
    | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok data =>
      obtain ⟨out,word⟩ := data
      simp at run
      obtain ⟨tbl,weights,run⟩ := bind_eq_ok run
      obtain ⟨packed,pub,run⟩ := bind_eq_ok run
      obtain ⟨linear,app,run⟩ := bind_eq_ok run
      obtain ⟨y,terminal,run⟩ := bind_eq_ok run
      simp [Native.xor_eq,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
        Native.compare_eq] at run
      split at run
      case isFalse => simp at run
      rename_i pass
      obtain ⟨res,done,run⟩ := bind_eq_ok run
      cases res
      case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      simp at run
      exact ⟨r,c,frame,seeded,_,live,_,after,_,mid,out,word,last,final,tbl,packed,linear,y,
        start,scalar,bound,innerRun,cross,stages,weights,pub,app,terminal,by simpa using pass,done,run⟩

end Ironwood.Verifier.Rust
