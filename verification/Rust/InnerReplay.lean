import Rust.FriendlyPoint
import Rust.Rounds
import Rust.Frobenius
import Rust.EntryDriver
import Boundary.Front

/-! Complete correspondence of the extracted `verify_inner_transcript`
with the raw oracle game (`Entry.innerGame` followed by `Tagged.body`),
and end-to-end prefix composition through `Front.game`. -/
noncomputable section
namespace Ironwood.Verifier.Rust.InnerReplay
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open epoch_joinsplit.inner epoch_joinsplit.inner.replay epoch_joinsplit.inner.skip
open Ironwood.Inner Ironwood.Privacy
open Ironwood.Boundary Ironwood.Boundary.Channel Ironwood.Boundary.FieldStream
open Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Verifier.Rust.FieldTrial Ironwood.Verifier.Rust.Driver
open Ironwood.Verifier.Rust.EntryCodec
open Ironwood.Verifier.Rust.Positions (digest)
open Ironwood.Verifier.Rust.Framing (Stored compress bytes)
open Ironwood.Security (Game Digest Key)
open DriftLab (Messages)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

def ungather : ℕ → List F128 → Tagged.Values
  | 0, _ => fun _ => 0
  | _ + 1, [] => fun _ => 0
  | n + 1, x :: xs => Function.update (ungather n xs) n x

theorem gather_ungather : ∀ (n : ℕ) (xs : List F128),
    xs.length = n → gather n (ungather n xs) = xs
  | 0, [], _ => rfl
  | n + 1, x :: xs, h => by
    rw [ungather, gather_step, gather_ungather n xs (Nat.succ.inj h)]

theorem ungather_gather : ∀ (n : ℕ) (ys : Tagged.Values),
    (∀ j ≥ n, ys j = 0) → ungather n (gather n ys) = ys
  | 0, ys, h => funext fun j => (h j (Nat.zero_le _)).symm
  | n + 1, ys, h => by
    let ys' := Function.update ys n 0
    have h' : ∀ j ≥ n, ys' j = 0 := fun j hj => by
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact Function.update_self ..
      · exact (Function.update_of_ne (by omega) ..).trans (h j hlt)
    have hgat : gather n ys = gather n ys' :=
      gather_eq fun j hj => (Function.update_of_ne (by omega) ..).symm
    rw [gather, ungather, hgat, ungather_gather n ys' h']
    funext j
    by_cases hj : j = n
    · subst hj; exact Function.update_self ..
    · simp [ys', Function.update_of_ne hj]

private theorem gather_getElem : ∀ (n : ℕ) (v : Tagged.Values) (i : ℕ), i < n →
    (gather n v)[i]? = some (v (n - 1 - i))
  | 0, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | n + 1, v, 0, _ => by simp [gather]
  | n + 1, v, i + 1, lt => by
    simp only [gather, List.getElem?_cons_succ]
    rw [gather_getElem n v i (by omega)]
    exact congrArg (fun k => some (v k)) (by omega)

def mixOf (c : InnerChals) (i : Fin 3) : F128 :=
  match i.val with
  | 0 => c.beta
  | 1 => c.gamma
  | _ => c.delta

def highOf (c : InnerChals) : Entry.High :=
  Entry.high fun i => c.y_outer.val[i.val]?.getD 0

def tapeOf (c : InnerChals) (h : offGrid c.z_skip) (out : Digest) : InnerTape where
  high := highOf c
  skip := ⟨c.z_skip, h⟩
  step := Tagged.step (ungather 21 c.x_sum.val)
  mix := mixOf c
  frob := ungather 7 c.rho.val
  origin := label (Bridge.respond out)

structure Represents (c : InnerChals) (t : InnerTape) (out : Digest) : Prop where
  outer : c.y_outer.val = List.ofFn (Entry.high.symm t.high)
  skip : c.z_skip = t.skip.val
  rounds : c.x_sum.val = List.ofFn fun i : Fin 21 => (t.step (20 - i.val) (initialPoint t.high i)).val
  mix : List.ofFn t.mix = [c.beta, c.gamma, c.delta]
  frob : c.rho.val = List.ofFn fun i : Fin 7 => t.frob (6 - i.val)
  origin : t.origin = label (Bridge.respond out)

theorem represents_tapeOf (c : InnerChals) (hout : c.y_outer.val.length = 14)
    (hoff : offGrid c.z_skip)
    (hrounds : RoundChecked (initialPoint (highOf c)) c.x_sum.val)
    (d : Digest) :
    Represents c (tapeOf c hoff d) d := by
  refine ⟨?_, rfl, ?_, rfl, ?_, rfl⟩
  · simp only [tapeOf, highOf, Equiv.symm_apply_apply]
    apply List.ext_getElem
    · simp [hout]
    · intro i hi1 hi2
      rw [List.getElem_ofFn, List.getElem?_eq_getElem hi1, Option.getD_some]
  · apply List.ext_getElem
    · rw [hrounds.1, List.length_ofFn]
    · intro i hi1 hi2
      rw [List.length_ofFn] at hi2
      rw [List.getElem_ofFn]
      have hget : c.x_sum.val[i]? = some (ungather 21 c.x_sum.val (20 - i)) := by
        conv_lhs => rw [← gather_ungather 21 c.x_sum.val hrounds.1]
        exact gather_getElem 21 _ i hi2
      have hne : ungather 21 c.x_sum.val (20 - i) ≠ 1 + initialPoint (highOf c) ⟨i, hi2⟩ := by
        intro heq
        exact hrounds.2 ⟨i, hi2⟩ (hget.trans (congrArg some heq))
      dsimp only [tapeOf]
      rw [Tagged.step, dite_eq_left hne]
      rw [List.getElem?_eq_getElem hi1] at hget
      exact Option.some.inj hget
  · apply List.ext_getElem
    · rw [c.rho.property, List.length_ofFn]; rfl
    · intro i hi1 hi2
      rw [List.length_ofFn] at hi2
      rw [List.getElem_ofFn]
      have hlen : c.rho.val.length = 7 := c.rho.property
      have hget : c.rho.val[i]? = some (ungather 7 c.rho.val (6 - i)) := by
        conv_lhs => rw [← gather_ungather 7 c.rho.val hlen]
        exact gather_getElem 7 _ i hi2
      rw [List.getElem?_eq_getElem hi1] at hget
      exact Option.some.inj hget

theorem length_mismatch {T0 : Type _} (inst : VerifierChannel T0)
    (packet_log : Usize) (proof : InnerProof) (pow : InnerPowConfig) (ch : T0)
    (bad : packet_log.val < 7 ∨ proof.cts.sumcheck.val.length ≠ packet_log.val ∨
      proof.nonces.sumcheck_nonces.val.length ≠ packet_log.val) :
    verify_inner_transcript inst packet_log proof pow ch =
      ok (.Err .LengthMismatch, ch) := by
  unfold verify_inner_transcript INNER_PKT_BITS
  by_cases h1 : packet_log < 7#usize
  · simp [h1]
  · rw [ite_eq_right h1]
    by_cases h2 : alloc.vec.Vec.len proof.cts.sumcheck != packet_log
    · simp [h2]
    · rw [ite_eq_right h2]
      have hlen1 : proof.cts.sumcheck.val.length = packet_log.val := by
        simpa [bne_iff_ne] using h2
      have h3 : (alloc.vec.Vec.len proof.nonces.sumcheck_nonces != packet_log) = true := by
        rcases bad with hlt | hne1 | hne2
        · exfalso; scalar_tac
        · exact absurd hlen1 hne1
        · rw [bne_iff_ne]
          intro e
          exact hne2 (congrArg UScalar.val e)
      simp [h3]

private theorem sc_congr (ns : Tagged.Nonces) :
    ∀ (n : ℕ) (cv : Digest) (msg : Sequence.Msg n) (z : Fin n → F128) (k₁ k₂ : Tagged.Then),
      (∀ d ys, (∀ j ≥ n, ys j = 0) → k₁ d ys = k₂ d ys) →
      Tagged.sc ns n cv msg z k₁ = Tagged.sc ns n cv msg z k₂
  | 0, cv, _, _, k₁, k₂, h => h cv (fun _ => 0) (fun _ _ => rfl)
  | n + 1, cv, msg, z, k₁, k₂, h => by
    simp only [Tagged.sc]
    congr 1
    funext d r
    split
    · refine sc_congr ns n d msg.2 (Fin.tail z) _ _ fun out ys hzero => h out _ fun j hj => ?_
      rw [Function.update_of_ne (by omega)]
      exact hzero j (by omega)
    · rfl

private theorem fb_congr (ns : Tagged.Nonces) :
    ∀ (n : ℕ) (cv : Digest) (msg : Messages F128 n) (k₁ k₂ : Tagged.Then),
      (∀ d ys, (∀ j ≥ n, ys j = 0) → k₁ d ys = k₂ d ys) →
      Tagged.fb ns n cv msg k₁ = Tagged.fb ns n cv msg k₂
  | 0, cv, _, k₁, k₂, h => h cv (fun _ => 0) (fun _ _ => rfl)
  | n + 1, cv, msg, k₁, k₂, h => by
    simp only [Tagged.fb]
    congr 1
    funext d r
    refine fb_congr ns n d msg.2 _ _ fun out ys hzero => h out _ fun j hj => ?_
    rw [Function.update_of_ne (by omega)]
    exact hzero j (by omega)

def PowMatches (pow : InnerPowConfig) : Prop :=
  pow.init_pow_bits = 5#u32 ∧
  pow.skip_pow_bits = 8#u32 ∧
  pow.sumcheck_pow_bits = 6#u32 ∧
  pow.rlc_pow_bits = 4#u32 ∧
  pow.frob_pow_bits = 4#u32

theorem inner_pow : PowMatches composition.recovery.INNER := by
  unfold composition.recovery.INNER InnerPowConfig.TARGET_128 PowMatches
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def Outcome (f : Channel.Table) (next : Tagged.Resume)
    (expected : Speculation.RawLog × Bool)
    (r : core.result.Result InnerChals InnerError × Live) : Prop :=
  match r.1 with
  | .Ok c => Valid f r.2 ∧ ∃ h : offGrid c.z_skip,
      Represents c (tapeOf c h (cv r.2)) (cv r.2) ∧
      play f (next (cv r.2) (tapeOf c h (cv r.2))) r.2 = expected
  | .Err _ => (r.2.history, false) = expected

private theorem vec3_elems {v : FieldTrial.Output} (hlen : v.val.length = 3) :
    ∃ b g d, v.val = [b, g, d] := by
  rcases hx : v.val with _ | ⟨b, _ | ⟨g, _ | ⟨d, _ | _⟩⟩⟩ <;> simp [hx] at hlen
  exact ⟨b, g, d, rfl⟩

private theorem recover_fn {k : ℕ} (v : Fin k → F128) :
    (fun i : Fin k => (List.ofFn v)[i.val]?.getD 0) = v := by
  funext i; simp

private theorem init_draw (f : Channel.Table) {s : Channel.State} {t : Live}
    (stored : Stored s t.channel) (pend : t.pending = s.calls)
    (ok : Sampling.Consistent f t.history)
    (room : s.pending.length ≤ 56) (p : Entry.Pins) (n : U64)
    (k : Entry.Result → Game Bool) (hnone : k none = .done false) :
    let expected := Ironwood.Table.play f
      (Raw.program (Front.chain k (Entry.innerGame n.bv p s))) (log f t.history s.calls)
    (methods f).verify_and_sample_vec t n 5#u32 14#usize ⦃ r =>
      match r.1 with
      | .Ok v =>
        Valid f r.2 ∧ v.val.length = 14 ∧
        let high := Entry.high fun i => v.val[i.val]?.getD 0
        play f (k (some (cv r.2, p, high))) r.2 = expected
      | .Err _ => (r.2.history, false) = expected ⦄ := by
  intro expected
  have hplay : expected = Ironwood.Table.play f
      (Raw.program (k (Entry.result n.bv f p s).2))
      (log f t.history (Entry.result n.bv f p s).1) := by
    dsimp only [expected]
    rw [Front.chain_play, Entry.inner_eq _ _ _ _ ok]
  dsimp only [methods]
  simp only [unfiltered, many, pend, bind_ok]
  apply WP.spec_bind (channel_eq f allFields () (fun _ => true) 14#usize (by intros; rfl) stored
    n core.num.U64.MAX 5#u32 (by decide) 4 (by decide) (by decide))
  intro resp result
  apply (WP.spec_ok _).mpr
  have same : prepare f s (5#u32).val = s := by simp [prepare, not_lt.mpr room]
  have hmax : core.num.U64.MAX = 18446744073709551615#u64 := rfl
  simp only [FieldTrial.outcome, Framing.nonceError, hmax,
    ite_eq_right (by decide : 5#u32 ≠ 0#u32), same, ite_true] at result
  rw [hplay, Entry.result]
  by_cases big : n ≥ 18446744073709551615#u64
  · rw [ite_eq_left big] at result
    obtain ⟨err, _, used⟩ := result
    simp only [Driver.finish, err, used, List.append_nil,
      ite_eq_left (show n.bv.toNat ≥ 2^64 - 1 from big), hnone]
    rfl
  · rw [ite_eq_right big] at result
    rw [ite_eq_right (show ¬n.bv.toNat ≥ 2^64 - 1 from big)]
    let b := block s 5 n.bv
    let z := stream f b 4
    by_cases pass : (Verifier.Query.eight (z 0) 7).val < 2^59
    · dsimp only [z, b] at pass
      rw [ite_eq_left pass]
      simp only [show (5#u32).val = 5 by rfl, show 64 - 5 = 59 by rfl, ite_eq_left pass] at result
      obtain ⟨vs, hok, eq, after, used⟩ := result
      have hrec : (fun i : Fin 14 => vs.val[i.val]?.getD 0) =
          output true z 14#usize (by decide) := by
        rw [eq]
        exact recover_fn _
      simp only [Driver.finish, hok, used]
      refine ⟨⟨?_, rfl, Channel.consistent f ok _⟩, by rw [eq, List.length_ofFn]; rfl, ?_⟩
      · rw [Driver.cv, after.cv]
        exact after
      · simp only [Driver.play, Driver.cv, after.cv, hrec]
        rfl
    · dsimp only [z, b] at pass
      rw [ite_eq_right pass]
      simp only [show (5#u32).val = 5 by rfl, show 64 - 5 = 59 by rfl, ite_eq_right pass] at result
      obtain ⟨err, _, used⟩ := result
      simp only [Driver.finish, err, used, hnone]
      rfl

private theorem listN_toList {T : Type} : ∀ (l : List T),
    (Data.ListN.ListN.fromList l).toList = l
  | [] => rfl
  | _ :: xs => congrArg (_ :: ·) (listN_toList xs)

private theorem vec_deref_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp only [alloc.vec.Vec.deref, Slice.from, Slice.val]
  exact listN_toList v.val

private theorem wp_continue {B A : Type} (x : A) :
    ok (core.ops.control_flow.ControlFlow.Continue (B := B) x) ⦃ y => y = .Continue x ⦄ :=
  (WP.spec_ok _).mpr rfl

attribute [local irreducible] Tagged.game Tagged.sc Tagged.fb

/-- Complete correspondence of the extracted `verify_inner_transcript` with
`Entry.innerGame` followed by `Tagged.body` on any stored incoming channel state. -/
theorem transcript_eq (f : Channel.Table) {a : Recovery.Frame} {proof : InnerProof}
    {responses : composition.bridge.Responses} (hmatch : Matches a proof responses)
    {pow : InnerPowConfig} (hpow : PowMatches pow)
    {s : Channel.State} (t : Live) (stored : Stored s t.channel)
    (pend : t.pending = s.calls) (cons : Sampling.Consistent f t.history)
    (room : s.pending.length ≤ 56) (p : Entry.Pins)
    (next : Entry.Pins → Tagged.Resume) :
    let step0 : Entry.Result → Game Bool
      | none => .done false
      | some (d, pins, high) => Tagged.body a d high (next pins)
    let expected := Ironwood.Table.play f
      (Raw.program (Front.chain step0 (Entry.innerGame (Entry.nonce a) p s)))
      (log f t.history s.calls)
    verify_inner_transcript (methods f) 21#usize proof pow t
      ⦃ r => Outcome f (next p) expected r ⦄ := by
  intro step0 expected
  have hsc_len : proof.cts.sumcheck.val.length = 21 := by
    rw [hmatch.rounds, List.length_ofFn]
  have hno_len : proof.nonces.sumcheck_nonces.val.length = 21 := by
    have h := congrArg List.length hmatch.roundNonce
    rwa [List.length_map, List.length_ofFn] at h
  have hn_init : proof.nonces.init_nonce.bv = Entry.nonce a := by
    apply BitVec.eq_of_toNat_eq
    rw [Entry.nonce, BitVec.toNat_setWidth_of_le (by decide)]
    exact hmatch.initial
  unfold verify_inner_transcript INNER_PKT_BITS
  rw [ite_eq_right (by decide : ¬(21#usize < 7#usize))]
  have hne1 : ¬((alloc.vec.Vec.len proof.cts.sumcheck != 21#usize) = true) := by
    rw [bne_iff_ne, not_not]
    exact UScalar.eq_of_val_eq hsc_len
  have hne2 : ¬((alloc.vec.Vec.len proof.nonces.sumcheck_nonces != 21#usize) = true) := by
    rw [bne_iff_ne, not_not]
    exact UScalar.eq_of_val_eq hno_len
  rw [ite_eq_right hne1, ite_eq_right hne2]
  step as ⟨outer_bits, hob⟩
  have hob14 : outer_bits = 14#usize := UScalar.eq_of_val_eq (by scalar_tac)
  rw [hob14, hpow.1]
  have hinit := init_draw f stored pend cons room p proof.nonces.init_nonce step0 rfl
  rw [hn_init] at hinit
  apply WP.spec_bind hinit
  rintro ⟨r0, ch1⟩ info0
  cases r0 with
  | Err e0 =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      InnerError.Insts.CoreConvertFromChannelError.from, Outcome]
    exact info0
  | Ok val =>
    obtain ⟨valid1, hval_len, hbody0⟩ := info0
    change play f (Tagged.body a (cv ch1) (Entry.high fun i => val.val[i.val]?.getD 0) (next p))
      ch1 = expected at hbody0
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨s_skip, hs_skip⟩
    have hs_skip_val : s_skip.val = List.ofFn (Tagged.pads a).skip := by
      rw [hs_skip, Array.val_to_slice, hmatch.skip]
    let c := Tagged.pads a
    let high := Entry.high fun i => val.val[i.val]?.getD 0
    let k_skip : Driver.Then := fun d x =>
      if h : offGrid x then
        Tagged.sc (Tagged.roundNonce a) 21 d c.rounds (initialPoint high) fun e ys =>
          Tagged.game .mix e (Entry.fields [c.a, c.b]) (a.nonces 23) fun j mix =>
            Tagged.fb (Tagged.frobNonce a) 7 j c.frob fun out rho =>
              next p out ⟨high, ⟨x, h⟩, Tagged.step ys, mix, rho, label (Bridge.respond out)⟩
      else .done false
    have hbody_skip : play f (Tagged.game .skip (cv ch1) (Entry.fields s_skip.val) (a.nonces 1)
        (Driver.one .skip rfl (fun z => decide (offGrid z)) k_skip)) ch1 = expected := by
      rw [← hbody0, hs_skip_val]
      unfold Tagged.body
      congr 2
      funext d z
      let z0 := z (0 : Fin 1)
      change (if decide (offGrid z0) = true then k_skip d z0 else .done false) =
        if h : offGrid z0 then _ else .done false
      unfold k_skip
      by_cases hz : offGrid z0
      · rw [ite_eq_left (decide_eq_true hz), dite_eq_left hz]
      · rw [ite_eq_right (by simp [hz]), dite_eq_right hz]
    rw [hpow.2.1, ← Std.bind_assoc (f := fun ch2 =>
      (methods f).verify_and_sample_filtered _ ch2 proof.nonces.skip_nonce 8#u32 ())]
    have hfilt_eq : ∀ z, (verify_inner_transcript.closure.Insts.CoreOpsFunctionFnTupleF128Bool
        (methods f)).call () z = ok (decide (offGrid z)) := by
      intro z
      have hspec := Native.skip_filter_eq (methods f) z
      cases hcall : (verify_inner_transcript.closure.Insts.CoreOpsFunctionFnTupleF128Bool
          (methods f)).call () z with
      | ret b => rw [hcall, WP.spec_ok] at hspec; exact congrArg ok hspec
      | div => rw [hcall] at hspec; simp at hspec
      | vis e _ => rw [hcall] at hspec; simp at hspec
    have hroom_skip : (absorb f (empty (cv ch1)) (Entry.fields s_skip.val)).pending.length ≤ 56 := by
      rw [hs_skip_val]
      exact InnerDraw.skip_room f (cv ch1) c.skip
    apply WP.spec_bind (Driver.filtered f .skip rfl _ () (fun z => decide (offGrid z)) k_skip
      hfilt_eq valid1 s_skip hroom_skip hmatch.skipNonce)
    rintro ⟨r1, ch3⟩ info1
    rw [hbody_skip] at info1
    cases r1 with
    | Err e1 =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        InnerError.Insts.CoreConvertFromChannelError.from, Outcome]
      exact info1
    | Ok val1 =>
      obtain ⟨valid3, hoff_dec, hcont1⟩ := info1
      have hoff : offGrid val1 := of_decide_eq_true hoff_dec
      dsimp only [k_skip] at hcont1
      rw [dite_eq_left hoff] at hcont1
      apply WP.spec_bind (wp_continue val1)
      rintro _ rfl
      let z_init : Fin 14 → F128 := fun i => val.val[i.val]?.getD 0
      have hval_eq : (alloc.vec.Vec.deref val).val = List.ofFn z_init := by
        rw [vec_deref_val]
        apply List.ext_getElem
        · simp [hval_len]
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
          dsimp only [z_init]
          rw [List.getElem?_eq_getElem hi1, Option.getD_some]
      apply WP.spec_bind (Native.full_packet_initial (alloc.vec.Vec.deref val) z_init hval_eq)
      intro y_pkt hy_pkt
      let k_rounds : Driver.Series := fun e xs =>
        Tagged.game .mix e (Entry.fields [c.a, c.b]) (a.nonces 23) fun j mix =>
          Tagged.fb (Tagged.frobNonce a) 7 j c.frob fun out rho =>
            next p out ⟨high, ⟨val1, hoff⟩, Tagged.step (ungather 21 xs), mix, rho,
              label (Bridge.respond out)⟩
      have hsc_data : proof.cts.sumcheck.val.map pairOf = flatten 21 c.rounds := by
        rw [hmatch.rounds, List.map_ofFn]
        dsimp only [c, Tagged.pads, Tagged.decode]
        rw [flatten_messages]
        rfl
      have hsc_eq : play f (Tagged.sc (Tagged.roundNonce a) 21 (cv ch3) c.rounds (initialPoint high)
          fun e ys => k_rounds e (gather 21 ys)) ch3 = expected := by
        rw [← hcont1]
        refine congrArg (fun g => play f g ch3) ?_
        refine sc_congr (Tagged.roundNonce a) 21 (cv ch3) c.rounds (initialPoint high) _ _ ?_
        intro e ys hzero
        dsimp only [k_rounds]
        rw [ungather_gather 21 ys hzero]
      have hy_deref : (alloc.vec.Vec.deref y_pkt).val = List.ofFn (initialPoint high) := by
        rw [vec_deref_val]
        exact hy_pkt
      apply WP.spec_bind (Driver.rounds_checked f proof pow (Tagged.roundNonce a) k_rounds
        (alloc.vec.Vec.deref y_pkt) hpow.2.2.1 hmatch.roundNonce valid3 c.rounds hsc_data
        (initialPoint high) hy_deref)
      rintro ⟨r2, ch4⟩ ⟨info2, hchecked2⟩
      rw [hsc_eq] at info2
      cases r2 with
      | Err e2 =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Outcome]
        exact info2
      | Ok val2 =>
        have hrounds_ok : RoundChecked (initialPoint high) val2.val := hchecked2 val2 rfl
        obtain ⟨valid4, hcont2⟩ := info2
        dsimp only [k_rounds] at hcont2
        apply WP.spec_bind (wp_continue val2)
        rintro _ rfl
        step as ⟨s_mix, hs_mix⟩
        have hs_mix_val : s_mix.val = [c.a, c.b] := by
          simp [hs_mix, Array.val_to_slice, Array.make_val, hmatch.left, hmatch.right, c]
        have hroom_mix : (absorb f (empty (cv ch4)) (Entry.fields s_mix.val)).pending.length ≤ 56 :=
          InnerDraw.room f (cv ch4) s_mix.val (by simp [hs_mix_val])
        let k_mix : Driver.Series := fun j xs =>
          Tagged.fb (Tagged.frobNonce a) 7 j c.frob fun out rho =>
            next p out ⟨high, ⟨val1, hoff⟩, Tagged.step (ungather 21 val2.val),
              (fun idx => xs[idx.val]?.getD 0), rho, label (Bridge.respond out)⟩
        have hmix_eq : play f (Tagged.game .mix (cv ch4) (Entry.fields s_mix.val) (a.nonces 23)
            (InnerDraw.checked .mix (fun _ => true) k_mix)) ch4 = expected := by
          rw [← hcont2, hs_mix_val]
          refine congrArg (fun g => play f g ch4) ?_
          apply congrArg (Tagged.game .mix (cv ch4) (Entry.fields [c.a, c.b]) (a.nonces 23))
          funext j mix
          unfold InnerDraw.checked k_mix
          simp only [ite_true]
          exact congrArg (fun m =>
            Tagged.fb (Tagged.frobNonce a) 7 j c.frob fun out rho =>
              next p out ⟨high, ⟨val1, hoff⟩, Tagged.step (ungather 21 val2.val),
                m, rho, label (Bridge.respond out)⟩) (recover_fn mix)
        have hcall_mix : (do
            let ch5 ← (methods f).observe_slice ch4 s_mix
            (methods f).verify_and_sample_vec ch5 proof.nonces.rlc_nonce pow.rlc_pow_bits 3#usize) =
          (Std.bind (Driver.observe f ch4 s_mix) (fun ch5 =>
            Driver.many f allFields ch5 proof.nonces.rlc_nonce (InnerDraw.width .mix)
              InnerDraw.limit (InnerDraw.fields .mix) ())) := by
          rw [hpow.2.2.2.1]
          simp only [methods, unfiltered, bind_ok]
          rfl
        rw [← Std.bind_assoc (f := fun ch5 =>
          (methods f).verify_and_sample_vec ch5 proof.nonces.rlc_nonce pow.rlc_pow_bits 3#usize),
          hcall_mix]
        apply WP.spec_bind (Driver.arrive f .mix allFields () (fun _ => true) k_mix
          (by intros; rfl) valid4 s_mix hroom_mix hmatch.mix)
        rintro ⟨r3, ch6⟩ info3
        rw [hmix_eq] at info3
        cases r3 with
        | Err e3 =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            InnerError.Insts.CoreConvertFromChannelError.from, Outcome]
          exact info3
        | Ok val3 =>
          obtain ⟨valid6, hlen3, _, hcont3⟩ := info3
          change val3.val.length = 3 at hlen3
          obtain ⟨beta0, gamma0, delta0, hval3⟩ := vec3_elems hlen3
          apply WP.spec_bind (wp_continue val3)
          rintro _ rfl
          step as ⟨beta, hbeta⟩
          step as ⟨gamma, hgamma⟩
          step as ⟨delta, hdelta⟩
          have hb_eq : beta = beta0 := by simp [hbeta, hval3]
          have hg_eq : gamma = gamma0 := by simp [hgamma, hval3]
          have hd_eq : delta = delta0 := by simp [hdelta, hval3]
          subst hb_eq hg_eq hd_eq
          dsimp only [k_mix] at hcont3
          let k_frob : Driver.Series := fun out rhos =>
            next p out ⟨high, ⟨val1, hoff⟩, Tagged.step (ungather 21 val2.val),
              (fun idx => val3.val[idx.val]?.getD 0), ungather 7 rhos, label (Bridge.respond out)⟩
          have hfrob_data : proof.cts.frob.val = flatten 7 c.frob := by
            rw [hmatch.frobenius]
            dsimp only [c, Tagged.pads, Tagged.decode]
            rw [flatten_messages]
          have hfrob_eq : play f (Tagged.fb (Tagged.frobNonce a) 7 (cv ch6) c.frob
              fun out rho => k_frob out (gather 7 rho)) ch6 = expected := by
            rw [← hcont3]
            refine congrArg (fun g => play f g ch6) ?_
            refine fb_congr (Tagged.frobNonce a) 7 (cv ch6) c.frob _ _ ?_
            intro out rho hzero
            dsimp only [k_frob]
            rw [ungather_gather 7 rho hzero]
          apply WP.spec_bind (Driver.frob f proof pow (Tagged.frobNonce a) k_frob
            hpow.2.2.2.2 hmatch.frobNonce valid6 c.frob hfrob_data)
          rintro ⟨r4, ch7⟩ info4
          rw [hfrob_eq] at info4
          cases r4 with
          | Err e4 =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Outcome]
            exact info4
          | Ok val4 =>
            obtain ⟨valid7, hcont4⟩ := info4
            apply WP.spec_bind (wp_continue val4)
            rintro _ rfl
            apply (WP.spec_ok _).mpr
            let chals : InnerChals := ⟨val, val1, val2, beta, gamma, delta, val4⟩
            have hmix_fn : (fun idx : Fin 3 => val3.val[idx.val]?.getD 0) = mixOf chals := by
              funext idx
              rcases idx with ⟨_ | _ | _ | n, hi⟩
              · simp [hval3, mixOf, chals]
              · simp [hval3, mixOf, chals]
              · simp [hval3, mixOf, chals]
              · omega
            have htape : (⟨high, ⟨val1, hoff⟩, Tagged.step (ungather 21 val2.val),
                (fun idx => val3.val[idx.val]?.getD 0), ungather 7 val4.val,
                label (Bridge.respond (cv ch7))⟩ : InnerTape) =
                tapeOf chals hoff (cv ch7) := by
              rw [hmix_fn]; rfl
            dsimp only [Outcome, k_frob] at hcont4 ⊢
            rw [htape] at hcont4
            exact ⟨valid7, hoff, represents_tapeOf chals hval_len hoff hrounds_ok (cv ch7), hcont4⟩

private theorem log_append (f : Channel.Table) (l : Speculation.RawLog) (xs ys : List Key) :
    log f l (xs ++ ys) = log f (log f l xs) ys := by
  simp only [Channel.log, List.foldl_append]

private theorem log_nil (f : Channel.Table) (l : Speculation.RawLog) :
    log f l [] = l := rfl

attribute [local irreducible] Tagged.body Crossing.game Channel.log

def runMessage (f : Channel.Table) (c : ChainedChannel) (prior : List Key)
    (m : EntryCodec.Message) (l : Speculation.RawLog) :
    Result (Option (Entry.Pins × composition.bridge.Responses × codec.WireReader × InnerChals) ×
      Speculation.RawLog × Option Live) := do
  let entered ← FieldTrial.enter f c m.root.to_slice prior
  match entered with
  | none => ok (none, l, none)
  | some (out, pins, pre) =>
    let (ch, trace) ← channel.ChainedChannel.absorb_fields (Framing.compress f) out m.values []
    let live₀ : Live := ⟨ch, log f l pre, trace⟩
    let (res, after) ← verify_inner_transcript (methods f) 21#usize m.inner
      composition.recovery.INNER live₀
    match res with
    | .Err _ => ok (none, after.history, some after)
    | .Ok chals => ok (some (pins, m.responses, m.rest, chals), after.history, some after)

theorem runMessage_eq (f : Channel.Table) {l : Speculation.RawLog}
    (valid : Sampling.Consistent f l) {a : Recovery.Frame} {m : EntryCodec.Message}
    (henc : Encodes a m) (hmatch : Matches a m.inner m.responses)
    {d : Digest} {c : ChainedChannel} (x : Security.Public)
    (hc : Stored (absorb f (empty d) (Entry.publicBytes (Entry.words x))) c)
    (next : Entry.Pins → Tagged.Resume) :
    let rawGame := Front.chain
      (fun
        | none => .done false
        | some (cv, pins, high) => Tagged.body a cv high (next pins))
      (Front.entry d x a)
    runMessage f c (absorb f (empty d) (Entry.publicBytes (Entry.words x))).calls m l ⦃ res =>
      match res.1 with
      | none => (res.2.1, false) = Ironwood.Table.play f (Raw.program rawGame) l
      | some (pins, responses, rest, chals) =>
        ∃ after, ∃ hoff : offGrid chals.z_skip,
          res.2 = (after.history, some after) ∧
          Valid f after ∧
          responses = m.responses ∧
          rest = m.rest ∧
          Represents chals (tapeOf chals hoff (cv after)) (cv after) ∧
          play f (next pins (cv after) (tapeOf chals hoff (cv after))) after =
            Ironwood.Table.play f (Raw.program rawGame) l ⦄ := by
  intro rawGame
  unfold runMessage
  apply WP.spec_bind (FieldTrial.enter_eq f c hc m.root.to_slice)
  intro entered hentered
  simp only [Array.val_to_slice, henc.root, ← Channel.append, Entry.public_eq] at hentered
  obtain ⟨out, rep, rfl⟩ := hentered
  apply WP.spec_bind (Framing.fields_loop f rep m.values)
  rintro ⟨ch, trace⟩ ⟨chStored, htrace⟩
  dsimp only at chStored htrace
  rw [henc.values, Entry.fields_eq] at chStored htrace
  let s₀ := absorb f (empty d) (Entry.headerBytes x a.root)
  let b₀ := block s₀ 0 0
  let z₀ := stream f b₀ 10
  let pins := (Entry.entrySplit z₀).2.1
  let pre := s₀.calls ++ squeezeKeys b₀ (List.range 11)
  let s₁ := absorb f (empty (z₀ 0).1) (Entry.answerBytes a.answers)
  have ok₀ : Sampling.Consistent f (log f l pre) := Channel.consistent f valid pre
  have room₁ : s₁.pending.length ≤ 56 := FieldTrial.remaining f _ _ (Entry.answer_len a.answers)
  apply WP.spec_bind (transcript_eq f hmatch inner_pow ⟨ch, log f l pre, trace⟩
    chStored htrace ok₀ room₁ pins next)
  rintro ⟨res, after⟩ htrans
  have hfront : Ironwood.Table.play f
      (Raw.program (Front.chain
        (fun
          | none => .done false
          | some (cv, p, high) => Tagged.body a cv high (next p))
        (Entry.innerGame (Entry.nonce a) pins s₁)))
      (log f (log f l pre) s₁.calls) =
      Ironwood.Table.play f (Raw.program rawGame) l := by
    dsimp only [rawGame]
    generalize (fun
      | none => Game.done false
      | some (cv, p, high) => Tagged.body a cv high (next p)) = k_step
    rw [Front.chain_play, Front.chain_play, Front.entry, Entry.public_eq, Entry.fields_eq,
      Entry.play _ _ _ _ _ valid, Entry.inner_eq _ _ _ _ ok₀]
    unfold Entry.run
    rw [← log_append]
  rw [hfront] at htrans
  cases res with
  | Err _ =>
    exact (WP.spec_ok _).mpr htrans
  | Ok chals =>
    obtain ⟨vafter, hoff, hrep, hplay⟩ := htrans
    exact (WP.spec_ok _).mpr ⟨after, hoff, rfl, vafter, rfl, rfl, hrep, hplay⟩

/-- Execute the RSM2 prefix from 200 public bytes and raw proof bytes through
`recovery::begin`, entry pin sampling, anchor absorption, and the extracted
`verify_inner_transcript`. -/
def runPrefix (f : Channel.Table) (seed : Aeneas.Std.Array U8 32#usize)
    (b : Statement.Input) (π : Slice U8) (dst : Slice F128)
    (l : Speculation.RawLog) :
    Result (Option (Entry.Pins × composition.bridge.Responses × codec.WireReader × InnerChals) ×
      Speculation.RawLog × Option Live) := do
  let w ← recovery.public_words b
  let (start, prior) ← composition.recovery.begin (Framing.compress f)
    seed 26#usize w.to_slice π 21#usize []
  match start with
  | .Err _ => ok (none, log f l prior, none)
  | .Ok (io, inner, responses) =>
    match io.wire with
    | .Write _ => ok (none, log f l prior, none)
    | .Read r =>
      let o ← EntryCodec.read r inner responses dst
      match o with
      | none => ok (none, log f l prior, none)
      | some m => runMessage f io.channel prior m l

theorem prefix_eq {C : R1CS.ChipCircuit} (dims : Dimensions C)
    (f : Channel.Table) {l : Speculation.RawLog} (valid : Sampling.Consistent f l)
    (seed : Aeneas.Std.Array U8 32#usize) (b : Statement.Input) (π : Slice U8)
    (dst : Slice F128) (len : dst.val.length = 2)
    (next : Recovery.Frame → Entry.Pins → Tagged.Resume) :
    let x := Statement.bytes b
    let d := Channel.seed (bytes seed.val)
    let rawGame : Game Bool :=
      match Recovery.parse (Entry.words x) (proof π.val) with
      | none => .done false
      | some a =>
        Front.chain
          (fun
            | none => .done false
            | some (cv, pins, high) => Tagged.body a cv high (next a pins))
          (Front.entry d x a)
    runPrefix f seed b π dst l ⦃ res =>
      Recovery.PublicPrefix (binary dims x) (Entry.words x) ∧
      match res.1 with
      | none => (res.2.1, false) = Ironwood.Table.play f (Raw.program rawGame) l
      | some (pins, responses, rest, chals) =>
        ∃ a after, ∃ hoff : offGrid chals.z_skip,
          Recovery.parse (Entry.words x) (proof π.val) = some a ∧
          res.2 = (after.history, some after) ∧
          Valid f after ∧
          responses.x = Recovery.value a.x ∧
          responses.y = Recovery.value a.y ∧
          rest.bytes = π ∧
          rest.pos.val = 1986 ∧
          Represents chals (tapeOf chals hoff (cv after)) (cv after) ∧
          play f (next a pins (cv after) (tapeOf chals hoff (cv after))) after =
            Ironwood.Table.play f (Raw.program rawGame) l ⦄ := by
  intro x d rawGame
  unfold runPrefix
  apply WP.spec_bind (EntryCodec.statement dims b)
  intro w hw
  apply WP.spec_bind (EntryCodec.begin_eq f seed w x hw.2 π)
  intro z started
  have pub : Recovery.PublicPrefix (binary dims x) (Entry.words x) := hw.2 ▸ hw.1
  unfold Initializes at started
  cases pass : Recovery.parse (Entry.words x) (proof π.val) with
  | none =>
    rw [pass] at started
    obtain ⟨_, rfl⟩ := started
    apply (WP.spec_ok _).mpr
    refine ⟨pub, ?_⟩
    simp [rawGame, pass, log_nil]
    rfl
  | some a =>
    rw [pass] at started
    obtain ⟨c, r, inner, v, rfl, hc, readOK, src, off⟩ := started
    apply WP.spec_bind (EntryCodec.read_eq π dst len pass r readOK src off)
    rintro _ ⟨m, rfl, henc, hmatch, hbytes, hpos⟩
    apply WP.spec_mono (runMessage_eq f valid henc hmatch x hc (next a))
    intro res hmsg
    refine ⟨pub, ?_⟩
    dsimp only [rawGame]
    rw [pass]
    cases hres : res.1 with
    | none =>
      rw [hres] at hmsg
      exact hmsg
    | some quad =>
      rcases quad with ⟨pins, responses, rest, chals⟩
      rw [hres] at hmsg
      obtain ⟨after, hoff, h2, vafter, rfl, rfl, hrep, hplay⟩ := hmsg
      exact ⟨a, after, hoff, rfl, h2, vafter, hmatch.x, hmatch.y, hbytes, hpos, hrep, hplay⟩

/-- Specialize `prefix_eq` directly to `Front.game` for any post-bridge continuation `k`. -/
theorem front_eq {C : R1CS.ChipCircuit} (dims : Dimensions C)
    (f : Channel.Table) {l : Speculation.RawLog} (valid : Sampling.Consistent f l)
    (seed : Aeneas.Std.Array U8 32#usize) (b : Statement.Input) (π : Slice U8)
    (dst : Slice F128) (len : dst.val.length = 2)
    (k : Recovery.Frame → Front.End) :
    let x := Statement.bytes b
    let d := Channel.seed (bytes seed.val)
    let rawGame : Game Bool :=
      match Recovery.parse (Entry.words x) (proof π.val) with
      | none => .done false
      | some a => Front.game d x a (binary dims x) (k a)
    runPrefix f seed b π dst l ⦃ res =>
      Recovery.PublicPrefix (binary dims x) (Entry.words x) ∧
      match res.1 with
      | none => (res.2.1, false) = Ironwood.Table.play f (Raw.program rawGame) l
      | some (pins, responses, rest, chals) =>
        ∃ a after, ∃ hoff : offGrid chals.z_skip,
          Recovery.parse (Entry.words x) (proof π.val) = some a ∧
          res.2 = (after.history, some after) ∧
          Valid f after ∧
          responses.x = Recovery.value a.x ∧
          responses.y = Recovery.value a.y ∧
          rest.bytes = π ∧
          rest.pos.val = 1986 ∧
          Represents chals (tapeOf chals hoff (cv after)) (cv after) ∧
          let t := tapeOf chals hoff (cv after)
          play f (Crossing.game (Front.input a (binary dims x) (cv after) t) (k a pins t)) after =
            Ironwood.Table.play f (Raw.program rawGame) l ⦄ := by
  intro x d rawGame
  have hgame : (match Recovery.parse (Entry.words x) (proof π.val) with
      | none => Game.done false
      | some a => Front.chain
          (fun
            | none => .done false
            | some (cv, pins, high) => Tagged.body a cv high fun out t =>
                Crossing.game (Front.input a (binary dims x) out t) (k a pins t))
          (Front.entry d x a)) = rawGame := by
    dsimp only [rawGame]
    cases Recovery.parse (Entry.words x) (proof π.val) with
    | none => rfl
    | some a => rfl
  have hstep := prefix_eq dims f valid seed b π dst len fun a pins out t =>
    Crossing.game (Front.input a (binary dims x) out t) (k a pins t)
  dsimp only at hstep
  change _ ⦃ res => Recovery.PublicPrefix (binary dims x) (Entry.words x) ∧ _ ⦄ at hstep
  rw [hgame] at hstep
  exact hstep

end Ironwood.Verifier.Rust.InnerReplay
