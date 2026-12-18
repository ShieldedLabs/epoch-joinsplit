import Rust.Replay
import Rust.Dispatch
import Boundary.Compression.OuterStage

/-! The Lean outer parser indexes a separate tail. Rust retains the
original slice. Relate their unread bytes, including the end check. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Wire
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result ControlFlow WP Drift
open epoch_joinsplit epoch_joinsplit.codec epoch_joinsplit.transcript
open Ironwood.Boundary Simulator.Flow EntryCodec
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def Aligned (origin : ByteArray) (r : WireReader) (w : WireIn) :=
  r.pos.val ≤ r.bytes.val.length ∧ w.offset ≤ w.bytes.size ∧
    w.bytes = origin ∧ ∃ xs, w.bytes = proof xs ∧ xs.drop w.offset = r.bytes.val.drop r.pos.val

theorem initial {π a r frame} (h : Decoded π a r frame) :
    Aligned a.tailBytes r ⟨a.tailBytes,0⟩ := by
  refine ⟨?_,Nat.zero_le _,rfl,_,h.tail.symm,List.drop_zero⟩
  rw [h.offset,h.source]
  exact h.fits.1

theorem finish {r w} (h : Aligned origin r w) :
    WireReader.finish r = ok (.Ok ()) ↔ w.offset = w.bytes.size := by
  obtain ⟨valid,ok,_,bytes,same,rest⟩ := h
  have len := congrArg List.length rest
  simp only [List.length_drop] at len
  rw [same,size] at ok ⊢
  simp only [WireReader.finish]
  split <;> simp <;> scalar_tac

private theorem read (r : WireReader) (valid : r.pos.val ≤ r.bytes.val.length) :
    WireReader.read_nonce r 4#usize ⦃ z =>
      ∀ v, z.1 = core.result.Result.Ok v →
        r.pos.val + 4 ≤ r.bytes.val.length ∧
        v.val = little (bytes ((r.bytes.val.drop r.pos.val).take 4)) ∧
        z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + 4 ⦄ := by
  unfold WireReader.read_nonce
  simp only [show (4#usize).val = 4 from rfl]
  apply WP.spec_bind (EntryCodec.take r 4#usize valid)
  rintro ⟨res,next⟩ h
  simp only [show (4#usize).val = 4 from rfl] at h
  split at h
  · rename_i fit
    obtain ⟨b,rfl,eq,src,pos⟩ := h
    step
    rw [z_post]
    step
    cases z with
    | Err _ =>
      have len : b.length = 4 := by change b.val.length = 4; rw [eq]; simp; omega
      exact False.elim (z_post len)
    | Ok a =>
      have same : a.val = b.val := z_post.1
      simp only [core.result.Result.unwrap]
      step*
      intro val heq
      cases heq
      refine ⟨fit,?_,src,pos⟩
      rw [i1_post,UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]
      change i.bv.toNat = _
      rw [i_post,BitVec.toNat_cast,value,same,eq]
      rfl
  · cases h
    step*

theorem nonce {r w} (h : Aligned origin r w) {v : U64} {next : WireReader}
    (run : WireReader.read_nonce r 4#usize = ok (.Ok v,next))
    {n : ℕ} (lt : v.val < n) :
    ∃ u, w.nonce n = some (⟨v.val,lt⟩,u) ∧ Aligned origin next u := by
  obtain ⟨fit,val,src,pos⟩ := Draw.post run (read r h.1) v rfl
  dsimp only at val fit src pos
  obtain ⟨_,le,orig,xs,same,rest⟩ := h
  have len := congrArg List.length rest
  simp only [List.length_drop] at len
  have enough : w.offset+4 ≤ w.bytes.size := by rw [same,size]; omega
  have eq : Drift.Data.readLE w.bytes w.offset 4 enough = v.val := by
    simp only [same,number,rest,val]
  refine ⟨⟨w.bytes,w.offset+4⟩,?_,?_,enough,orig,xs,same,?_⟩
  · simp only [WireIn.nonce,dite_eq_left enough,eq,dite_eq_left lt]; rfl
  · rw [src,pos]; omega
  · dsimp only
    rw [src,pos,← List.drop_drop,rest,List.drop_drop]

theorem positions {r w} (h : Aligned origin r w) (f : Channel.Table)
    {s : Channel.State} {c : ChainedChannel} (stored : Framing.Stored s c)
    (stage : outer.Stage) (bits : stage.query_bits = 18#u32)
    (small : stage.log_n.val < 32) (fit : stage.queries.val ≤ 2^stage.log_n.val)
    {v : alloc.vec.Vec Usize} {next : WireReader} {after : OracleChannel (List Security.Key)}
    (run : outer.exchange.read_and_verify_positions (Framing.keyOracle f) r ⟨c,s.calls⟩ stage =
      ok (.Ok v,next,after)) :
    ∃ i u d p, w.nonce (2^32) = some (i,u) ∧ Aligned origin next u ∧
      Positions.wire small p = v.val ∧
      Framing.Stored (Channel.empty d after.oracle) after.channel ∧
      ∀ l, Sampling.Consistent f l →
        Drift.Table.play f (Raw.program (Channel.positionGame (by omega : stage.log_n.val ≤ 64)
          stage.queries.val (BitVec.ofNat 64 i.val) s)) (Channel.log f l s.calls) =
          (Channel.log f l after.oracle,some (d,p)) := by
  unfold outer.exchange.read_and_verify_positions at run
  obtain ⟨⟨res,reader⟩,get,run⟩ := Draw.bind_eq_ok run
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok n =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,bits] at run
    obtain ⟨lim,shift,run⟩ := Draw.bind_eq_ok run
    have same : lim = 4294967296#u64 := (Result.ok_injective shift).symm
    subst lim
    obtain ⟨⟨res,out⟩,draw,run⟩ := Draw.bind_eq_ok run
    cases res with
    | Err e =>
      obtain ⟨_,_,run⟩ := Draw.bind_eq_ok run
      cases Result.ok_injective run
    | Ok y =>
      cases Result.ok_injective run
      obtain ⟨valid,d,p,wire,kept,play⟩ := Replay.positions f stored n _ _ small fit draw
      obtain ⟨u,readEq,aligned⟩ := nonce h get valid
      refine ⟨_,u,d,p,readEq,aligned,wire,kept,?_⟩
      have bv : BitVec.ofNat 64 n.val = n.bv := by
        apply BitVec.eq_of_toNat_eq
        exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt n.bv.isLt)
      dsimp only
      rw [bv]
      exact play

end Ironwood.Verifier.Rust.Wire
