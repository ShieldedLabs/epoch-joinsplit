import Rust.FriendlyPoint
import Rust.Rounds
import Rust.Frobenius
import Boundary.Compression.Front

/-! Successful production inner transcript verification advances the
raw game to the bridge with exactly the challenges returned by Rust. -/
noncomputable section
namespace Ironwood.Verifier.Rust.InnerReplay
open Aeneas Aeneas.Std Result WP Drift
open epoch_joinsplit epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open epoch_joinsplit.inner epoch_joinsplit.inner.replay epoch_joinsplit.inner.skip
open Ironwood.Inner Ironwood.Boundary FieldStream Simulator Simulator.Flow
open Ironwood.Composition (InnerTape)
open Ironwood.Security (Digest)
open Driver EntryCodec
open First (methods)
open InnerDraw (Clean play)
open Draw (bind_eq_ok post)
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000

structure Represents (c : InnerChals) (t : InnerTape) (out : Digest) : Prop where
  outer : c.y_outer.val = List.ofFn (Entry.high.symm t.high)
  skip : c.z_skip = t.skip.val
  rounds : c.x_sum.val = List.ofFn fun i : Fin 21 => (t.step (20 - i.val) (initialPoint t.high i)).val
  mix : List.ofFn t.mix = [c.beta, c.gamma, c.delta]
  frob : c.rho.val = List.ofFn fun i : Fin 7 => t.frob (6 - i.val)
  origin : t.origin = label (Bridge.respond out)

def PowMatches (pow : InnerPowConfig) : Prop :=
  pow.init_pow_bits = 5#u32 ∧
  pow.skip_pow_bits = 8#u32 ∧
  pow.sumcheck_pow_bits = 6#u32 ∧
  pow.rlc_pow_bits = 4#u32 ∧
  pow.frob_pow_bits = 4#u32

theorem inner_pow : PowMatches composition.recovery.INNER := by
  unfold composition.recovery.INNER InnerPowConfig.TARGET_128 PowMatches
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

attribute [local irreducible] Tagged.game Tagged.sc Tagged.fb Tagged.body
  Front.chain Front.begin Channel.log Raw.program Drift.Table.play Crossing.game

theorem transcript_eq (f : Channel.Table) {a : Recovery.Frame} {proof : InnerProof}
    {responses : composition.bridge.Responses} (hmatch : Matches a proof responses)
    {pow : InnerPowConfig} (hpow : PowMatches pow)
    {s : Channel.State} {c after : Live} (stored : First.Tracks s c)
    (room : s.pending.length ≤ 56) (p : Entry.Pins) {chals : InnerChals}
    (run : verify_inner_transcript (methods f) 21#usize proof pow c = ok (.Ok chals,after)) :
    ∃ t out, Represents chals t out ∧ Clean out after ∧
      ∀ (I : Composition.Circuit) (next : Front.End) l, Sampling.Consistent f l →
        Drift.Table.play f (Raw.program (Front.chain (Front.begin a I next)
          (Entry.innerGame (Entry.nonce a) p s))) (Channel.log f l s.calls) =
          play f l after (Crossing.game (Front.input a I out t) (next p t)) := by
  obtain ⟨initBits,skipBits,scBits,mixBits,fbBits⟩ := hpow
  unfold verify_inner_transcript at run
  dsimp only at run
  split at run
  · cases Result.ok_injective run
  split at run
  · cases Result.ok_injective run
  split at run
  · cases Result.ok_injective run
  obtain ⟨n,sub,run⟩ := bind_eq_ok run
  have width : n = 14#usize := post (P := fun t => t = 14#usize) sub
    (by unfold INNER_PKT_BITS; step; scalar_tac)
  subst n
  obtain ⟨⟨r,ch1⟩,init,run⟩ := bind_eq_ok run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      InnerError.Insts.CoreConvertFromChannelError.from] at run
  | Ok outer =>
  rw [initBits] at init
  obtain ⟨cv,z,values,clean,entry⟩ := InnerDraw.initial f a p stored room hmatch.initial init
  obtain ⟨cf,hcf,run⟩ := bind_eq_ok run
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  subst cf
  obtain ⟨skip,hs,run⟩ := bind_eq_ok run
  have input : skip.val = List.ofFn (Tagged.pads a).skip := by
    have eq := post (P := fun t => t = proof.cts.skip.to_slice) hs (by step; assumption)
    rw [eq,Array.val_to_slice,hmatch.skip]
  obtain ⟨ch2,obs,run⟩ := bind_eq_ok run
  obtain ⟨⟨r,ch3⟩,trial,run⟩ := bind_eq_ok run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      InnerError.Insts.CoreConvertFromChannelError.from] at run
  | Ok x =>
  rw [skipBits] at trial
  obtain ⟨accepted,d,ys,hx,kept,skipDraw⟩ := InnerDraw.filtered f clean obs hmatch.skipNonce
    .skip rfl (by rw [input]; exact InnerDraw.skip_room _ _ _) trial
  have off : offGrid x := of_decide_eq_true (post accepted (Native.skip_filter_eq (methods f) x)).symm
  rw [input] at skipDraw
  obtain ⟨cf,hcf,run⟩ := bind_eq_ok run
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  subst cf
  obtain ⟨packet,pack,run⟩ := bind_eq_ok run
  have point := post pack (Native.full_packet_initial outer.deref z (by simp [alloc.vec.Vec.deref,values]))
  obtain ⟨⟨r,ch4⟩,sc,run⟩ := bind_eq_ok run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok xs =>
  let pads := Tagged.pads a
  have data : proof.cts.sumcheck.val.map pairOf = flatten 21 pads.rounds := by
    rw [hmatch.rounds,List.map_ofFn]
    dsimp only [pads,Tagged.pads,Tagged.decode]
    rw [flatten_messages]
    rfl
  obtain ⟨e,vs,roundValues,kept',roundDraw⟩ := rounds f proof pow _ packet.deref scBits
    hmatch.roundNonce pads.rounds data (initialPoint (Entry.high z))
    (by simp [alloc.vec.Vec.deref,point]) kept sc
  obtain ⟨cf,hcf,run⟩ := bind_eq_ok run
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  subst cf
  obtain ⟨pair,hp,run⟩ := bind_eq_ok run
  have inputs : pair.val = [pads.a,pads.b] := by
    have eq := post (P := fun t => t =
      (Aeneas.Std.Array.make 2#usize [proof.cts.m_a,proof.cts.m_b]).to_slice) hp (by step; assumption)
    simp [eq,Array.val_to_slice,Array.make_val,hmatch.left,hmatch.right,pads]
  obtain ⟨ch5,seen,run⟩ := bind_eq_ok run
  obtain ⟨⟨r,ch6⟩,mixed,run⟩ := bind_eq_ok run
  cases r with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      InnerError.Insts.CoreConvertFromChannelError.from] at run
  | Ok coeffs =>
  rw [mixBits] at mixed
  obtain ⟨j,mix,mixValues,kept'',mixDraw⟩ := InnerDraw.mix f kept' seen hmatch.mix
    (by simp [inputs]) mixed
  rw [inputs] at mixDraw
  have triple : coeffs.val = [mix 0,mix 1,mix 2] := mixValues
  simp [core.result.Result.Insts.CoreOpsTry.branch,alloc.vec.Vec.index_usize,triple] at run
  obtain ⟨⟨r,ch7⟩,fb,run⟩ := bind_eq_ok run
  cases r with
  | Err err => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok rho =>
  have fbData : proof.cts.frob.val = flatten 7 pads.frob := by
    rw [hmatch.frobenius]
    dsimp only [pads,Tagged.pads,Tagged.decode]
    rw [flatten_messages]
  obtain ⟨out,rs,rhoValues,final,fbDraw⟩ := frob f proof pow _ fbBits hmatch.frobNonce
    pads.frob fbData kept'' fb
  obtain ⟨cf,hcf,run⟩ := bind_eq_ok run
  simp at hcf
  subst cf
  cases Result.ok_injective run
  let tape : InnerTape := ⟨Entry.high z,⟨x,off⟩,Tagged.step vs,mix,rs,label (Bridge.respond out)⟩
  refine ⟨tape,out,⟨?_,rfl,roundValues,rfl,rhoValues,rfl⟩,final,?_⟩
  · simp only [tape,Equiv.symm_apply_apply]; exact values
  intro I next l ok
  rw [Front.chain_play,entry _ ok]
  simp only [Front.begin,Tagged.body]
  change play f l ch1 _ = _
  erw [skipDraw _ _ ok,← hx,dite_eq_left off,roundDraw _ _ ok,mixDraw _ _ ok,fbDraw _ _ ok]

end Ironwood.Verifier.Rust.InnerReplay
