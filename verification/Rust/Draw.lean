import Rust.FieldTrial

/-! Successful field draws on the production channel, including nonce
bounds, work, the predicate, the next CV and the exact compression trace. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Draw
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.transcript epoch_joinsplit.transcript.cursor epoch_joinsplit.field.gf128
open Ironwood.Boundary FieldStream Framing Cursor CompressionWords Ironwood.Verifier.Query
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {y : β}
    (h : (m >>= k) = ok y) : ∃ x, m = ok x ∧ k x = ok y := by
  change Std.bind m k = ok y at h
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k' => simp at h
  | div => simp at h

theorem post {T : Type} {x : T} {m : Result T} {P : T → Prop}
    (h : m = ok x) (spec : m ⦃ P ⦄) : P x := by
  rw [h,spec_ok] at spec
  exact spec

variable (f : Channel.Table) {s : Channel.State} {c : ChainedChannel}
    (h : Stored s c) (nonce bitsLimit : U64) (bits : U32) (le : bits.val ≤ 64)

def ValidNonce (n lim : U64) (bits : U32) :=
  if bits = 0#u32 then n = 0#u64 else n < lim

def request (s : Channel.State) (n : U64) (bits : U32) :=
  Channel.block (Channel.prepare f s bits.val) bits.val n.bv

include h le in
theorem checked {cur : XofCursor} {mid : ChainedChannel} {log : List Security.Key}
    (run : channel.ChainedChannel.checked_cursor (keyOracle f) c nonce bits bitsLimit s.calls =
      ok (.Ok cur,mid,log)) (m : ℕ) :
    let q := request f s nonce bits
    let z := stream f q m
    ValidNonce nonce bitsLimit bits ∧ (eight (z 0) 7).val < 2^(64-bits.val) ∧
    digest cur.next_cv = (z 0).1 ∧ 0 < cur.pos.val ∧ family cur.cv cur.block = q ∧
    Offset (decide (bits > 0#u32)) z 0 cur ∧ cur.next_counter.val = 1 ∧
    log = trace (Channel.prepare f s bits.val).calls q 1 := by
  intro q z
  unfold channel.ChainedChannel.checked_cursor at run
  have valid : ValidNonce nonce bitsLimit bits := by
    unfold ValidNonce
    split
    · rename_i hz
      by_contra ne
      simp [hz,ne] at run
    · rename_i nz
      have pos : bits > 0#u32 := by scalar_tac
      by_contra bad
      simp [nz,pos,show nonce ≥ bitsLimit by scalar_tac] at run
  have nz : bits = 0#u32 → (nonce != 0#u64) ≠ true := by
    intro eq
    unfold ValidNonce at valid
    rw [ite_eq_left eq] at valid
    simp [valid]
  have hi : bits > 0#u32 → ¬ nonce ≥ bitsLimit := by
    intro pos
    unfold ValidNonce at valid
    split at valid <;> scalar_tac
  have step : ∃ cv block t,
      channel.ChainedChannel.prepare (keyOracle f) c bits s.calls = ok ((cv,block),mid,t) ∧
      ∃ b, (if bits > 0#u32 then channel.with_nonce block nonce else ok block) = ok b ∧
      XofCursor.start (keyOracle f) cv b bits t = ok (some cur,log) := by
    split at run
    all_goals
      try rw [ite_eq_right (nz (by assumption))] at run
      split at run
      all_goals
        try rw [ite_eq_right (hi (by assumption))] at run
        obtain ⟨⟨⟨cv,block⟩,ch,t⟩,prep,run⟩ := bind_eq_ok run
        obtain ⟨b,hb,run⟩ := bind_eq_ok run
        obtain ⟨⟨o,cs⟩,take,run⟩ := bind_eq_ok run
        cases o <;> simp [core.option.Option.ok_or] at run
        obtain ⟨rfl,rfl,rfl⟩ := run
        exact ⟨cv,block,t,prep,b,by split <;> first | exact hb | contradiction,take⟩
  obtain ⟨cv,block,t,prep,b,withNonce,take⟩ := step
  obtain ⟨⟨_,src⟩,same,loaded⟩ := post prep (prepare_eq f h bits)
  dsimp only at src same loaded
  have id : family cv b = q := by
    unfold family q request Channel.block
    rw [same]
    split at withNonce
    · have yes : bits.val > 0 := by scalar_tac
      rw [ite_eq_left yes,post withNonce (read_tagged loaded nonce)]
    · cases Result.ok_injective withNonce
      rw [ite_eq_right (show ¬ bits.val > 0 by scalar_tac),read_loaded loaded]
  have initial := Cursor.start f cv b bits le t m
  rw [take,spec_ok] at initial
  dsimp only at initial
  rw [id,src] at initial
  obtain ⟨calls,paid,next,pos,here,atZero⟩ := initial
  refine ⟨valid,paid,next,pos,here,atZero,?_,calls⟩
  obtain ⟨j,_,ctr,_,align⟩ := atZero
  have size : front (decide (bits > 0#u32)) ≤ 4 := by unfold front; split <;> decide
  omega

include h le in
theorem verified_fields {A : Type} (pred : core.ops.function.Fn A (Slice F128) Bool)
    (k : Usize) (a : A) (m : ℕ) (small : m+1 < 2^64)
    (fit : k.val*2 ≤ front (decide (bits > 0#u32)) + m*8)
    {v : alloc.vec.Vec F128} {after : ChainedChannel} {log : List Security.Key}
    (run : channel.ChainedChannel.verify_fields pred (keyOracle f) c nonce bits bitsLimit
      k a s.calls = ok (.Ok v,after,log)) :
    let w := decide (bits > 0#u32)
    let q := request f s nonce bits
    let z := stream f q m
    ValidNonce nonce bitsLimit bits ∧ (eight (z 0) 7).val < 2^(64-bits.val) ∧
    v.val = List.ofFn (FieldTrial.output w z k fit) ∧ pred.call a v.deref = ok true ∧
    Stored (Channel.empty (z 0).1 log) after ∧
    log = trace (Channel.prepare f s bits.val).calls q (FieldTrial.count w k.val) := by
  intro w q z
  unfold channel.ChainedChannel.verify_fields at run
  obtain ⟨⟨res,mid,src⟩,trial,run⟩ := bind_eq_ok run
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok cur =>
    obtain ⟨valid,paid,next,pos,here,off,counter,logEq⟩ :=
      checked f h nonce bitsLimit bits le trial m
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨⟨values,last,calls⟩,vec,run⟩ := bind_eq_ok run
    obtain ⟨yes,accepted,run⟩ := bind_eq_ok run
    split at run
    · rename_i check
      subst yes
      obtain ⟨ch,commit,run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      let prior := (Channel.prepare f s bits.val).calls
      have srcEq : src = trace prior q cur.next_counter.val := by rw [counter]; exact logEq
      rw [srcEq] at vec
      obtain ⟨items,aligned,positive,stable,history⟩ :=
        post vec (FieldTrial.vector w z k fit f q prior small cur here rfl off pos)
      have stored := post commit (reset mid last.next_cv log)
      rw [stable,next] at stored
      rw [FieldTrial.calls aligned positive] at history
      exact ⟨valid,paid,items,accepted,stored,history⟩
    · cases Result.ok_injective run

end Ironwood.Verifier.Rust.Draw
