import Rust.InnerAlgebraic
import Rust.BridgeDraw

/-! Bridge arithmetic and transcript in the translated verifier. -/
noncomputable section
namespace Ironwood.Verifier.Rust.BridgeProof
open Aeneas Aeneas.Std Result WP Drift
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.composition.bridge
open epoch_joinsplit.outer.layout
open Ironwood.Boundary Simulator Simulator.Flow
open Ironwood.Composition (InnerTape Opening)
open Native (sq_ok mul_ok xor_eq compare_eq)
open First (methods)
open InnerDraw (Clean)
open EntryCodec (Live)
open Draw (bind_eq_ok post)
open InnerAlgebraic (ExpansionMatches)
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

theorem target (b : Batched) : b.target = ok (b.base.target + b.responses.x ^ 2 +
    b.a * b.responses.x + b.d * b.responses.y) := by
  simp only [Batched.target,sq_ok,mul_ok,xor_eq,bind_ok]

variable (f : Channel.Table) (a : Crossing.Input)
    {port : Usize} {chals : inner.InnerChals} {cts : inner.InnerCts} {v : Responses}
    {c after : Live}

structure Bound (port : Usize) (t : InnerTape) (b : Batched) : Prop where
  base : ExpansionMatches port t a.plan b.base
  response : b.u = Crossing.u a f
  x : b.responses.x = a.x
  y : b.responses.y = a.y
  left : b.a = (Crossing.ad a f).1
  right : b.d = (Crossing.ad a f).2

theorem batch {t : InnerTape}
    (alg : composition.bridge.expand port chals cts ⦃ z => ExpansionMatches port t a.plan z ⦄)
    (x : v.x = a.x) (y : v.y = a.y) (clean : Clean a.cv c) {b : Batched}
    (run : verify_batch (methods f) port chals cts v c = ok (.Ok b,after)) :
    Bound f a port t b ∧ Crossing.u a f ≠ 0 ∧ Clean (Bridge.resume f (Crossing.j a f)) after ∧
      after.oracle = (c.oracle ++ counters (Crossing.start a) 0) ++ counters (Crossing.j a f) 0 := by
  unfold verify_batch at run
  obtain ⟨base,hbase,run⟩ := bind_eq_ok run
  obtain ⟨⟨res,ch⟩,sample,run⟩ := bind_eq_ok run
  cases res with
  | Err _ => cases Result.ok_injective run
  | Ok u =>
  obtain ⟨hu,kept,calls⟩ := BridgeDraw.response f a clean sample
  subst u
  obtain ⟨zero,hz,run⟩ := bind_eq_ok run
  cases Result.ok_injective (show ok (0 : F128) = ok zero from hz)
  obtain ⟨test,ht,run⟩ := bind_eq_ok run
  rw [compare_eq] at ht
  cases Result.ok_injective ht
  split at run
  · cases Result.ok_injective run
  rename_i nonzero
  have nz : Crossing.u a f ≠ 0 := by simpa using nonzero
  obtain ⟨pair,hp,run⟩ := bind_eq_ok run
  have inputs : pair.val = [a.x,a.y] := by
    have eq := post (P := fun t => t =
      (Aeneas.Std.Array.make 2#usize [v.x,v.y]).to_slice) hp (by step; assumption)
    simp [eq,Array.val_to_slice,Array.make_val,x,y]
  obtain ⟨mid,obs,run⟩ := bind_eq_ok run
  obtain ⟨⟨r,last⟩,trial,run⟩ := bind_eq_ok run
  cases r with
  | Err _ => cases Result.ok_injective run
  | Ok vec =>
  obtain ⟨values,final,more⟩ := BridgeDraw.mixing f a kept inputs obs trial
  simp [alloc.vec.Vec.index_usize,values] at run
  obtain ⟨hb,ha⟩ := run
  rw [← hb,← ha]
  exact ⟨⟨post hbase alg,rfl,x,y,rfl,rfl⟩,nz,final,by rw [more,calls]⟩

def rhs (b : Composition.Batch) (alpha : F128) :=
  Opening.target b.response.plan + b.response.x ^ 2 +
    b.a * b.response.x + b.d * b.response.y + b.mu * alpha

structure Represents (port : Usize) (t : InnerTape) (schedule : MaskSchedule)
    (vc : VerifiedCrossing) (b : Composition.Batch) (alpha : F128) : Prop where
  base : ExpansionMatches port t b.response.plan vc.batch.base
  response : vc.batch.u = b.response.u
  x : vc.batch.responses.x = b.response.x
  y : vc.batch.responses.y = b.response.y
  left : vc.batch.a = b.a
  right : vc.batch.d = b.d
  masks : vc.mask_weights.schedule = schedule
  weights : ∃ w, vc.mask_weights.weights.val = List.ofFn w ∧ b.weights = Weights.place w
  coefficient : vc.alpha = alpha
  target : vc.target = rhs b alpha

attribute [local irreducible] Crossing.v Crossing.game Raw.program Drift.Table.play Channel.log

theorem crossing {t : InnerTape} {masks : MaskSchedule} {mask : MaskOpening}
    (count : masks.total_masks.val = 2696)
    (alg : composition.bridge.expand port chals cts ⦃ z => ExpansionMatches port t a.plan z ⦄)
    (x : v.x = a.x) (y : v.y = a.y) (mu : mask.value = a.mu) (nonce : mask.nonce.val = a.i.toNat)
    (clean : Clean a.cv c) {vc : VerifiedCrossing}
    (run : verify_crossing (methods f) port masks chals cts v mask c = ok (.Ok vc,after)) :
    ∃ d b alpha, Represents port t masks vc b alpha ∧ b.response.plan = a.plan ∧ Clean d after ∧
      ∀ k l, Sampling.Consistent f l →
        InnerDraw.play f l c (Crossing.game a k) = InnerDraw.play f l after (k d b alpha) := by
  unfold verify_crossing at run
  obtain ⟨⟨r,ch⟩,bat,run⟩ := bind_eq_ok run
  cases r with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok b =>
  obtain ⟨bound,nz,start,calls⟩ := batch f a alg x y clean bat
  obtain ⟨cf,branch,run⟩ := bind_eq_ok run
  simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
  subst cf
  obtain ⟨⟨r,ch2⟩,weights,run⟩ := bind_eq_ok run
  cases r with
  | Err err =>
    obtain ⟨_,_,run⟩ := bind_eq_ok run
    cases Result.ok_injective run
  | Ok mw =>
  obtain ⟨schedule,vec,kept,more⟩ := BridgeDraw.weights f a start count weights
  obtain ⟨s,hs,run⟩ := bind_eq_ok run
  have input : s.val = [a.mu] := by
    have eq := post (P := fun t => t =
      (Aeneas.Std.Array.make 1#usize [mask.value]).to_slice) hs (by step; assumption)
    simp [eq,Array.val_to_slice,Array.make_val,mu]
  obtain ⟨mid,obs,run⟩ := bind_eq_ok run
  obtain ⟨n,conv,run⟩ := bind_eq_ok run
  have number : n.val = a.i.toNat := by
    apply Eq.trans _ nonce
    have cast : core.convert.num.FromU64U16.from mask.nonce = UScalar.cast .U64 mask.nonce := rfl
    rw [cast] at conv
    exact post (P := fun t => t.val = mask.nonce.val) conv (by step; scalar_tac)
  obtain ⟨limit,shift,run⟩ := bind_eq_ok run
  have lim : limit = 65536#u64 := (Result.ok_injective shift).symm
  subst limit
  obtain ⟨⟨r,last⟩,draw,run⟩ := bind_eq_ok run
  cases r with
  | Err err =>
    obtain ⟨_,_,run⟩ := bind_eq_ok run
    cases Result.ok_injective run
  | Ok values =>
  rw [outer.MASK_BITS] at draw
  obtain ⟨legal,tag,alpha,final,used⟩ := BridgeDraw.alpha f a kept input obs number draw
  simp [alloc.vec.Vec.index_usize,alpha,F128.ZERO,compare_eq,target,mul_ok,xor_eq] at run
  split at run
  · cases Result.ok_injective run
  rename_i nonzero
  cases Result.ok_injective run
  refine ⟨Bridge.resume f (Crossing.trial a f),Crossing.v a f,(Crossing.result a f).2,?_,by rw [Crossing.v],final,?_⟩
  · unfold Crossing.v
    refine ⟨bound.base,bound.response,bound.x,bound.y,bound.left,bound.right,
      schedule,⟨_,vec,rfl⟩,rfl,?_⟩
    simp only [rhs,bound.base.target,bound.x,bound.y,bound.left,bound.right,mu]
  intro k l ok
  unfold InnerDraw.play
  rw [Crossing.play_eq _ _ _ _ (Channel.consistent f ok _),Crossing.play,ite_eq_right nz,
    ite_eq_right (not_le.mpr legal),ite_eq_left ⟨tag,nonzero⟩,used,more,calls]
  simp only [Crossing.fourth,Crossing.third,Crossing.second,Crossing.first,recorded,
    Channel.log,List.foldl_append]

end Ironwood.Verifier.Rust.BridgeProof
