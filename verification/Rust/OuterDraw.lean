import Rust.First
import Rust.Wire

/-! Replay a bounded, four-byte work nonce and its field vector through
the production exchange. Both fold and link draws use this operation. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Wire
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.codec epoch_joinsplit.transcript
open Ironwood.Boundary FieldStream Simulator Simulator.Flow
open First (methods Tracks)
open EntryCodec (Live)
open Draw (bind_eq_ok post)
open Anchors (Values)
open Ironwood.Security (Digest Game)
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {r w} (aligned : Aligned r w) (f : Channel.Table)
    {s : Channel.State} {c : Live} (tracked : Tracks s c)
    {v : Values} {after : Live} {reader : WireReader} {X : Type}

include aligned tracked in
theorem bounded (bits : U32) (positive : 0 < bits.val) (le : bits.val ≤ 64)
    (k : Usize) (limit : U64)
    (next : Digest → Fin (2^bits.val) × (Fin k.val → field.gf128.F128) → Game (Option X))
    (run : outer.exchange.read_and_draw_bounded (methods f) r c bits k 4#usize limit =
      ok (.Ok v,reader,after)) :
    ∃ i u d z, w.nonce limit.val = some (i,u) ∧ Aligned reader u ∧
      v.val = List.ofFn z.2 ∧ Framing.Stored (Channel.empty d after.oracle) after.channel ∧
      ∀ l, Sampling.Consistent f l →
        Table.play f (Raw.program (Squeeze.prepare (Split.tagged bits.val k.val le) bits.val
          next s (BitVec.ofNat 64 i.val))) (Channel.log f l s.calls) =
        Table.play f (Raw.program (next d z)) (Channel.log f l after.oracle) := by
  unfold outer.exchange.read_and_draw_bounded at run
  obtain ⟨⟨res,r'⟩,get,run⟩ := bind_eq_ok run
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok nonce' =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨⟨res,out⟩,draw,run⟩ := bind_eq_ok run
    cases res with
    | Err e =>
      obtain ⟨_,_,run⟩ := bind_eq_ok run
      cases Result.ok_injective run
    | Ok y =>
      cases Result.ok_injective run
      simp [OracleChannel.Insts.Epoch_joinsplitTranscriptVerifierChannel.verify_and_sample_filtered_vec,
        tracked.2] at draw
      obtain ⟨⟨res,ch,t⟩,trial,outcome⟩ := bind_eq_ok draw
      cases Result.ok_injective outcome
      let sp := Split.tagged bits.val k.val le
      have work : decide (bits > 0#u32) = true := decide_eq_true positive
      have fit : k.val*2 ≤ front (decide (bits > 0#u32)) + sp.more*8 := by
        rw [work]; exact (Split.minimal_work _ _).mp le_rfl
      have size : FieldTrial.count (decide (bits > 0#u32)) k.val = sp.more+1 := by
        rw [work]
        change 1 + (k.val*2+7-3)/8 = (2*k.val+4)/8+1
        omega
      have small : sp.more+1 < 2^64 := by
        have lt : k.val < 2^64 := by
          have bound := k.bv.isLt
          change k.val < 2^System.Platform.numBits at bound
          rcases System.Platform.numBits_eq with h|h <;> rw [h] at bound <;> omega
        change (2*k.val+4)/8+1 < 2^64
        omega
      obtain ⟨valid,_,fields,stored,replay⟩ :=
        Replay.fields f tracked.1 nonce' limit bits le _ k () sp next small fit size trial
      rw [Draw.ValidNonce,ite_eq_right (by scalar_tac)] at valid
      obtain ⟨u,parsed,moved⟩ := nonce aligned get (show nonce'.val < limit.val from valid)
      refine ⟨_,u,_,sp.read f (Draw.request f s nonce' bits),parsed,moved,?_,stored,?_⟩
      · rw [fields]
        let b := Draw.request f s nonce' bits
        have tagged (paid : Bool) (eq : paid = true)
            (fits : k.val * 2 ≤ front paid + sp.more * 8) :
            FieldTrial.output paid (stream f b sp.more) k fits = (sp.read f b).2 := by
          subst paid
          exact Replay.tagged f bits.val le k b
        exact congrArg List.ofFn (tagged _ work fit)
      · have bv : BitVec.ofNat 64 nonce'.val = nonce'.bv := by
          apply BitVec.eq_of_toNat_eq
          exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt nonce'.bv.isLt)
        dsimp only
        rw [bv]
        exact replay

private theorem fold_limit (stage : outer.Stage) (le : stage.fold_bits.val + 7 < 64) :
    outer.exchange.fold_bound stage ⦃ out => out.val = 2^(stage.fold_bits.val+7) ⦄ := by
  unfold outer.exchange.fold_bound
  step as ⟨i,add⟩
  step as ⟨out,shift⟩
  have bound : 2^i.val < U64.size := by
    rw [show U64.size = 2^64 by scalar_tac]
    exact Nat.pow_lt_pow_right (by decide) (by scalar_tac)
  rw [shift,Nat.one_shiftLeft,Nat.mod_eq_of_lt bound,add]

include aligned tracked in
theorem fold_coins (stage : outer.Stage) (positive : 0 < stage.fold_bits.val)
    (le : stage.fold_bits.val + 7 < 64) (k : Usize)
    (next : Digest → Fin (2^stage.fold_bits.val) × (Fin k.val → field.gf128.F128) →
      Game (Option X))
    (run : outer.exchange.read_fold_coins (methods f) r c stage k =
      ok (.Ok v,reader,after)) :
    ∃ i u d z, w.nonce (2^(stage.fold_bits.val+7)) = some (i,u) ∧ Aligned reader u ∧
      v.val = List.ofFn z.2 ∧ Framing.Stored (Channel.empty d after.oracle) after.channel ∧
      ∀ l, Sampling.Consistent f l →
        Table.play f (Raw.program (Squeeze.prepare (Split.tagged stage.fold_bits.val k.val
          (by omega)) stage.fold_bits.val next s (BitVec.ofNat 64 i.val)))
          (Channel.log f l s.calls) =
        Table.play f (Raw.program (next d z)) (Channel.log f l after.oracle) := by
  unfold outer.exchange.read_fold_coins at run
  obtain ⟨limit,get,draw⟩ := bind_eq_ok run
  have value := post get (fold_limit stage le)
  rw [← value]
  exact bounded aligned f tracked stage.fold_bits positive (by omega) k limit next draw

end Ironwood.Verifier.Rust.Wire
