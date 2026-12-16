import Rust.FieldChannel

/-! Compose the extracted buffer, squeeze, field loop and verification
steps in the order used by Exchange::points and verify_inner_transcript. -/
noncomputable section
namespace Ironwood.Verifier.Rust.FieldTrial
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Verifier.Rust.Positions Ironwood.Boundary Ironwood.Boundary.Channel
open Ironwood.Verifier.Rust.Framing (Stored readBlock compress bytes reset)
open Ironwood.Security (Key Digest)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable (f : Channel.Table)

private theorem recover {k : ℕ} (v : Fin k → F128) :
    (fun i : Fin k => (List.ofFn v)[i.val]?.getD 0) = v := by
  funext i
  simp

def always : Accept Unit :=
  ⟨⟨⟨fun _ _ => ok true⟩,fun u _ => ok (true,u)⟩,fun _ _ => ok true⟩

def draw (c : ChainedChannel) (n : U64) (bits : U32) (k : Usize) (prior : List Key) :=
  channel.ChainedChannel.verify_fields always (compress f) (xof f) c n bits
    18446744073709551615#u64 k () prior []

def verdict (p : Entry.Pins) (r : Response) : List Key × Entry.Result :=
  (keys r,match r.1 with
    | .Err _ => none
    | .Ok xs => some (digest r.2.1.cv,p,Entry.high fun i => xs.val[i.val]?.getD 0))

theorem verify {s : State} {c : ChainedChannel} (h : Stored s c)
    (room : s.pending.length ≤ 56) (p : Entry.Pins) (n : U64) :
    draw f c n 5#u32 14#usize s.calls ⦃ r => verdict p r = Entry.result n.bv f p s ⦄ := by
  apply WP.spec_mono (channel_eq f always () (fun _ => true) 14#usize (by intros; rfl) h
    n 18446744073709551615#u64 5#u32 (by decide) 4 (by decide) (by decide))
  intro r result
  have same : prepare f s (5#u32).val = s := by simp [prepare,not_lt.mpr room]
  simp only [outcome,Framing.nonceError,ite_eq_right (by decide : 5#u32 ≠ 0#u32),same,
    ite_true] at result
  rw [Entry.result]
  by_cases big : n ≥ 18446744073709551615#u64
  · rw [ite_eq_left big] at result
    obtain ⟨err,_,used⟩ := result
    simp only [verdict,err,used,List.append_nil,ite_eq_left (show n.bv.toNat ≥ 2^64-1 from big)]
  rw [ite_eq_right big] at result
  rw [ite_eq_right (show ¬ n.bv.toNat ≥ 2^64-1 from big)]
  let b := block s 5 n.bv
  let z := FieldStream.stream f b 4
  by_cases pass : (Query.eight (z 0) 7).val < 2^59
  · dsimp only [z,b] at pass
    rw [ite_eq_left pass]
    simp only [show (5#u32).val = 5 by rfl,show 64-5 = 59 by rfl,ite_eq_left pass] at result
    obtain ⟨vs,ok,eq,stored,used⟩ := result
    simp only [verdict,ok,used,stored.cv,empty,eq]
    erw [recover]
    rfl
  · dsimp only [z,b] at pass
    rw [ite_eq_right pass]
    simp only [show (5#u32).val = 5 by rfl,show 64-5 = 59 by rfl,ite_eq_right pass] at result
    obtain ⟨err,_,used⟩ := result
    simp only [verdict,err,used]
    rfl

def enter (c : ChainedChannel) (xs : Slice U8) (prior : List Key) :
    Result (Option (ChainedChannel × Entry.Pins × List Key)) := do
  let (ch,prev) ← channel.ChainedChannel.absorb (compress f) c xs prior
  let r ← draw f ch 0#u64 0#u32 40#usize prev
  match r.1 with
  | .Err _ => ok none
  | .Ok v => ok (some (r.2.1,Entry.pins (fun i => v.val[i.val]?.getD 0),keys r))

theorem enter_eq {r : State} (c : ChainedChannel) (h : Stored r c) (xs : Slice U8) :
    let s := absorb f r (bytes xs.val)
    let b := block s 0 0
    let z := FieldStream.stream f b 10
    enter f c xs r.calls ⦃ o => ∃ ch, Stored (empty (z 0).1) ch ∧
      o = some (ch,(Entry.entrySplit z).2.1,s.calls ++ squeezeKeys b (List.range 11)) ⦄ := by
  intro s b z
  unfold enter
  apply WP.spec_bind (Framing.absorb_eq f h xs)
  rintro ⟨ch,prev⟩ ⟨stored,hp⟩
  dsimp only at stored hp
  subst prev
  apply WP.spec_bind (channel_eq f always () (fun _ => true) 40#usize (by intros; rfl) stored
    0#u64 18446744073709551615#u64 0#u32 (by decide) 10 (by decide) (by decide))
  intro result status
  have pass : (Query.eight (z 0) 7).val < 2^64 := (Query.eight (z 0) 7).isLt
  dsimp only [z,b,s] at pass
  simp only [outcome,Framing.nonceError,ite_true,show (0#u32).val = 0 by rfl,
    show U64.bv 0#u64 = 0 by rfl,prepare,lt_self_iff_false,false_and,ite_false,Nat.sub_zero,
    ite_eq_left pass] at status
  obtain ⟨vs,ok,eq,after,used⟩ := status
  rw [ok]
  apply (WP.spec_ok _).mpr
  refine ⟨_,after,?_⟩
  simp only [used,eq]
  erw [recover]
  rfl

theorem remaining (d : Digest) (ys : Bytes) (len : ys.length = 32) :
    (absorb f (empty d) ys).pending.length ≤ 56 := by
  rw [Channel.chunk _ _ _ (by simp [empty, len])]
  simp [empty, len]

def replay (c : ChainedChannel) (xs ys : Slice U8) (n : U64) :
    Result (List Key × Entry.Result) := do
  let result ← enter f c xs []
  match result with
  | none => ok ([],none)
  | some (out,p,pre) =>
    let (ch,trace) ← channel.ChainedChannel.absorb (compress f) out ys []
    let v ← draw f ch n 5#u32 14#usize trace
    let (calls,result) := verdict p v
    ok (pre ++ calls,result)

/-- No freshness assumption. The consistent prefix may contain any
subset of counters in any order, including those of the child. -/
theorem game {d : Digest} {c : ChainedChannel} (h : Stored (empty d) c)
    (xs ys : Slice U8) (size : ys.val.length = 32) (n : U64)
    {l : DriftLab.Log Raw.O} (valid : Sampling.Consistent f l) :
    let g := Entry.game n.bv d (bytes xs.val) (bytes ys.val)
    replay f c xs ys n ⦃ o =>
      o = Entry.run n.bv f d (bytes xs.val) (bytes ys.val) ∧
      (log f l o.1,o.2) = Ironwood.Table.play f (Raw.program g) l ⦄ := by
  intro g
  unfold replay
  apply WP.spec_bind (enter_eq f c h xs)
  rintro _ ⟨out,stored,rfl⟩
  apply WP.spec_bind (Framing.absorb_eq f stored ys)
  rintro ⟨ch,trace⟩ ⟨chStored,cs⟩
  dsimp only at chStored cs
  subst trace
  apply WP.spec_bind (verify f chStored (remaining f _ _ (by simp [bytes,size]))
    (Entry.entrySplit (FieldStream.stream f (block (absorb f (empty d) (bytes xs.val)) 0 0) 10)).2.1 n)
  intro v eq
  apply (WP.spec_ok _).mpr
  unfold g
  rw [Entry.play _ _ _ _ _ valid]
  unfold Entry.run
  simp only [← eq]
  exact ⟨rfl,rfl⟩

end Ironwood.Verifier.Rust.FieldTrial
