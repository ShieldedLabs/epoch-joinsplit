import Rust.MerkleParent

/-! Position-bound multi-block leaves, including the start and end flags,
the stage identifier and every intermediate chaining value. -/
noncomputable section
namespace Ironwood.Verifier.Rust.OuterMerkle
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.compression epoch_joinsplit.field.gf128
open epoch_joinsplit.commitment.merkle.blake3
open Drift Binary Folding
open Ironwood.Security (Key)
open Ironwood.Boundary Simulator Simulator.Flow
open Ironwood.Inner (GF128)
open CompressionWords (CV Buffer)
open Framing (first readBlock keyOracle)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

private theorem pair_cast_shift (x xs : U64) (hxs : xs.val = x.val >>> 32) :
    CompressionWords.pair (UScalar.cast .U32 x) (UScalar.cast .U32 xs) = x.val := by
  have hx : x.val < 2 ^ 64 := x.bv.isLt
  simp only [CompressionWords.pair, UScalar.cast_val_eq, hxs, Nat.shiftRight_eq_div_pow]
  change x.val % 4294967296 ||| ((x.val / 4294967296 % 4294967296) <<< 32) = x.val
  rw [Nat.mod_eq_of_lt (show x.val / 4294967296 < 4294967296 by omega),
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show x.val % 4294967296 < 2 ^ 32 by omega),
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]
  exact Nat.mod_add_div x.val (2 ^ 32)

private theorem query_halves_bits (e : F128) :
    Verifier.Query.halves (Commitment.LaneCodec.bits e) =
      (Commitment.LaneCodec.halves e 0, Commitment.LaneCodec.halves e 1) := by
  have hval := Commitment.LaneCodec.bits_value e
  have h0 := (Commitment.LaneCodec.halves e 0).isLt
  apply Prod.ext <;> apply Fin.ext
  · rw [Verifier.Query.low, hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · rw [Verifier.Query.high, hval, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 64),
      Nat.div_eq_of_lt h0, Nat.zero_add]

theorem f128_block_to_u32x16_eq (elems : Slice F128) (hlen : elems.val.length = 4) :
    f128_block_to_u32x16 elems ⦃ p =>
      p.2 = 64#u32 ∧
        readBlock p.1 = Commitment.LaneCodec.quad
          (fun j : Fin 4 => Commitment.LaneCodec.bits (elems.val[j.val]'(by omega))) ⦄ := by
  unfold f128_block_to_u32x16
  have hloop : f128_block_to_u32x16_loop elems (Array.repeat 16#usize 0#u32) 0#usize ⦃ m1 =>
      ∀ k (hk : k < 4) (h0 : 4 * k < m1.val.length) (h1 : 4 * k + 1 < m1.val.length)
        (h2 : 4 * k + 2 < m1.val.length) (h3 : 4 * k + 3 < m1.val.length),
        let e := elems.val[k]'(by omega)
        CompressionWords.pair (m1.val[4 * k]'h0) (m1.val[4 * k + 1]'h1) =
          (Commitment.LaneCodec.halves e 0).val ∧
        CompressionWords.pair (m1.val[4 * k + 2]'h2) (m1.val[4 * k + 3]'h3) =
          (Commitment.LaneCodec.halves e 1).val ⦄ := by
    unfold f128_block_to_u32x16_loop
    apply loop.spec_decr_nat
      (fun (p : Buffer × Usize) => 4 - p.2.val)
      (fun p => p.2.val ≤ 4 ∧
        ∀ k, k < p.2.val → ∀ (hk4 : k < 4) (h0 : 4 * k < p.1.val.length)
          (h1 : 4 * k + 1 < p.1.val.length) (h2 : 4 * k + 2 < p.1.val.length)
          (h3 : 4 * k + 3 < p.1.val.length),
          let e := elems.val[k]'(by omega)
          CompressionWords.pair (p.1.val[4 * k]'h0) (p.1.val[4 * k + 1]'h1) =
            (Commitment.LaneCodec.halves e 0).val ∧
          CompressionWords.pair (p.1.val[4 * k + 2]'h2) (p.1.val[4 * k + 3]'h3) =
            (Commitment.LaneCodec.halves e 1).val)
    · rintro ⟨m, j⟩ ⟨hle, hdone⟩
      dsimp only at *
      unfold f128_block_to_u32x16_loop.body
      by_cases hlt : j < Slice.len elems
      · have hlt' : j.val < 4 := by scalar_tac
        rw [ite_eq_left hlt]
        step as ⟨e, he⟩
        simp only [Native.lo_eq,Native.hi_eq,bind_ok]
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro k hk hk4 h0 h1 h2 h3
        subst a m3 m2 m1
        by_cases heq : k = j.val
        · subst k
          simp only [Std.Array.set_val_eq, List.getElem_set, i1_post, i4_post, i6_post, i9_post, ← he, ↓reduceIte]
          repeat rw [ite_eq_right (by omega)]
          have split := query_halves_bits e
          have low := congrArg (fun a => a.1.val) split
          have high := congrArg (fun a => a.2.val) split
          simp only [Verifier.Query.low] at low
          simp only [Verifier.Query.high] at high
          rw [i2_post,i5_post,i7_post,i10_post]
          rw [pair_cast_shift _ i3 i3_post,pair_cast_shift _ i8 i8_post]
          change (Native.lowLimb e).toNat = _ ∧ (Native.highLimb e).toNat = _
          simp [Native.lowLimb, Native.highLimb, ← low, ← high, Nat.shiftRight_eq_div_pow]
          have := (Commitment.LaneCodec.bits e).isLt
          omega
        · have hm_len : m.val.length = 16 := m.property
          simp only [Std.Array.set_val_eq, List.getElem_set, i1_post, i4_post, i6_post, i9_post]
          repeat rw [ite_eq_right (by omega)]
          exact hdone k (by omega) hk4 (by omega) (by omega) (by omega) (by omega)
      · rw [ite_eq_right hlt]
        have heq : j.val = 4 := by scalar_tac
        apply (WP.spec_ok _).mpr
        intro k hk h0 h1 h2 h3
        exact hdone k (by omega) hk h0 h1 h2 h3
    · exact ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩
  apply WP.spec_bind hloop
  intro m1 hdone
  have hm1_len : m1.val.length = 16 := m1.property
  have hlen_u : Slice.len elems = 4#usize := UScalar.eq_of_val_eq hlen
  rw [hlen_u]
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  let i2 : U32 := UScalar.cast .U32 i1
  apply (WP.spec_ok _).mpr
  refine ⟨UScalar.eq_of_val_eq (by change (UScalar.cast .U32 i1).val = 64; rw [UScalar.cast_val_eq, hi1]; decide), ?_⟩
  apply Verifier.Query.eight.injective
  have hquad_apply (g : Fin 4 → FiatShamir.Blake3.Word) :
      Commitment.LaneCodec.quad g = ((g 0, g 1), (g 2, g 3)) := rfl
  have height_apply (a b c d : FiatShamir.Blake3.Word) :
      Verifier.Query.eight ((a, b), (c, d)) =
        ![(Verifier.Query.halves a).1, (Verifier.Query.halves a).2,
          (Verifier.Query.halves b).1, (Verifier.Query.halves b).2,
          (Verifier.Query.halves c).1, (Verifier.Query.halves c).2,
          (Verifier.Query.halves d).1, (Verifier.Query.halves d).2] := rfl
  rw [readBlock, Equiv.apply_symm_apply, hquad_apply, height_apply]
  funext idx
  fin_cases idx <;>
    (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
     rw [query_halves_bits]
     apply Fin.ext
     simp only [Fin.val_ofNat]
     try rw [(hdone 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1, Nat.mod_eq_of_lt (Fin.isLt _)]
     try rw [(hdone 0 (by omega) (by omega) (by omega) (by omega) (by omega)).2, Nat.mod_eq_of_lt (Fin.isLt _)]
     try rw [(hdone 1 (by omega) (by omega) (by omega) (by omega) (by omega)).1, Nat.mod_eq_of_lt (Fin.isLt _)]
     try rw [(hdone 1 (by omega) (by omega) (by omega) (by omega) (by omega)).2, Nat.mod_eq_of_lt (Fin.isLt _)]
     try rw [(hdone 2 (by omega) (by omega) (by omega) (by omega) (by omega)).1, Nat.mod_eq_of_lt (Fin.isLt _)]
     try rw [(hdone 2 (by omega) (by omega) (by omega) (by omega) (by omega)).2, Nat.mod_eq_of_lt (Fin.isLt _)]
     try rw [(hdone 3 (by omega) (by omega) (by omega) (by omega) (by omega)).1, Nat.mod_eq_of_lt (Fin.isLt _)]
     try rw [(hdone 3 (by omega) (by omega) (by omega) (by omega) (by omega)).2, Nat.mod_eq_of_lt (Fin.isLt _)]
     simp only [query_halves_bits]
     rfl)

private theorem counter_bv_eq (stage_id : U16) (leaf_pos : U64) (hpos : leaf_pos.val < 2 ^ 48)
    (b n : ℕ) (width : 2 ^ b = n * 4) :
    let fmt := Commitment.LaneCodec.layout stage_id.bv b n width
    (((BitVec.ofNat 64 stage_id.val) <<< 48) ||| leaf_pos.bv) = fmt.counter leaf_pos.val := by
  intro fmt
  apply BitVec.eq_of_toNat_eq
  have hs : stage_id.val < 2 ^ 16 := stage_id.hBounds
  have hlp : leaf_pos.bv.toNat < 2 ^ 48 := hpos
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : stage_id.val < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : stage_id.val * 2 ^ 48 < 2 ^ 64),
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlp, Nat.shiftLeft_eq]
  simp only [Commitment.Layout.counter, fmt, Commitment.LaneCodec.layout,
    BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpos]
  rfl

private theorem leaf_flags_eq (k n : ℕ) (f0 : U32)
    (hf0 : f0 = if k = 0 then 1#u32 else 0#u32)
    (f1 : U32) (hf1 : f1 = if k + 1 = n then f0 ||| 2#u32 else f0) :
    f1.bv = Commitment.Leaf.flags k (decide (k + 1 = n)) := by
  subst hf1 hf0
  unfold Commitment.Leaf.flags
  by_cases hlast : k + 1 = n <;> by_cases hk : k = 0
  · rw [ite_eq_left hlast, decide_eq_true hlast, ite_eq_left hk, ite_eq_left hk]; decide
  · rw [ite_eq_left hlast, decide_eq_true hlast, ite_eq_right hk, ite_eq_right hk]; decide
  · rw [ite_eq_right hlast, decide_eq_false hlast, ite_eq_left hk, ite_eq_left hk]; decide
  · rw [ite_eq_right hlast, decide_eq_false hlast, ite_eq_right hk, ite_eq_right hk]; decide

private theorem pack_block_eq {b n : ℕ} (stage_id : BitVec 16) (width : 2 ^ b = n * 4)
    (cube : Cube b GF128) (k : Fin n) :
    ((Commitment.LaneCodec.layout stage_id b n width).pack cube) k =
      Commitment.LaneCodec.quad (fun j : Fin 4 =>
        Commitment.LaneCodec.bits ((Verifier.Leaf.lanes cube)[4 * k.val + j.val]'(by
          rw [Verifier.Leaf.length_lanes, width]; omega))) := by
  change Commitment.LaneCodec.quad _ = Commitment.LaneCodec.quad _
  apply congrArg Commitment.LaneCodec.quad
  funext j
  have hlane : (Verifier.Leaf.lanes cube)[4 * k.val + j.val]'(by
      rw [Verifier.Leaf.length_lanes, width]; omega) =
    cube ((Drift.Coding.index b).symm ⟨4 * k.val + j.val, by rw [width]; omega⟩) := by
    simp [Verifier.Leaf.lanes]
  rw [hlane, Equiv.curry_apply, Function.curry, Equiv.arrowCongr_apply]
  dsimp only [Function.comp_apply]
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
  congr 1
  apply congrArg cube
  apply congrArg (Drift.Coding.index b).symm
  ext
  simp [finProdFinEquiv, Nat.mul_comm 4 k.val, Nat.add_comm j.val]

theorem hash_leaf_with_eq (f : Channel.Table) (stage_id : U16) (leaf_pos : U64)
    (leaf : Slice F128) {b n : ℕ} (width : 2 ^ b = n * 4)
    (hn_pos : 1 ≤ n) (hn_le : n ≤ 16) (hpos : leaf_pos.val < 2 ^ 48)
    (cube : Cube b GF128) (hleaf : leaf.val = Verifier.Leaf.lanes cube)
    (prior : List Key) {l : Speculation.RawLog} (consistent : Sampling.Consistent f l) :
    let fmt := Commitment.LaneCodec.layout stage_id.bv b n width
    hash_leaf_with (keyOracle f) prior stage_id leaf_pos leaf ⦃ out =>
      (Channel.log f l out.2, toDigest out.1) =
          Drift.Table.play f
            (Raw.program (Tree.blocks fmt.iv (fmt.counter leaf_pos.val) fmt.blocks true (fmt.pack cube)))
            (Channel.log f l prior) ⦄ := by
  intro fmt
  let l₀ := Channel.log f l prior
  have hleaf_len : leaf.val.length = n * 4 := by
    rw [hleaf, Verifier.Leaf.length_lanes, width]
  unfold hash_leaf_with
  step as ⟨emp, hemp⟩
  have hnot_emp : ¬emp := by scalar_tac
  have hle64 : Slice.len leaf ≤ 64#usize := by change leaf.val.length ≤ 64; omega
  simp only [massert, hnot_emp, hle64, ↓reduceIte, Bool.false_eq_true, not_false_eq_true, lift, bind_ok]
  let id64 : U64 := UScalar.cast .U64 stage_id
  have hs_bnd : stage_id.val < 2 ^ 16 := stage_id.hBounds
  have hid64_bv : id64.bv = BitVec.ofNat 64 stage_id.val := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stage_id.val < 2 ^ 64)]
    change id64.val = stage_id.val
    rw [UScalar.cast_val_eq]
    show stage_id.val % 2 ^ 64 = stage_id.val
    exact Nat.mod_eq_of_lt (by omega)
  let shifted_id : U64 := ⟨id64.bv <<< 48⟩
  have hsh_ok : (id64 <<< 48#i32) = ok shifted_id := rfl
  rw [hsh_ok, bind_ok]
  have hcounter_bv : (shifted_id ||| leaf_pos).bv = fmt.counter leaf_pos.val := by
    change (shifted_id.bv ||| leaf_pos.bv) = _
    have hs_bv : shifted_id.bv = (BitVec.ofNat 64 stage_id.val) <<< 48 := by
      change (id64.bv <<< 48) = _
      rw [hid64_bv]
    rw [hs_bv]
    exact counter_bv_eq stage_id leaf_pos hpos b n width
  let counter : U64 := shifted_id ||| leaf_pos
  step as ⟨i4, hi4⟩
  step as ⟨num_blocks, hnb⟩
  have hnb_val : num_blocks.val = n := by rw [hnb, hi4]; change (leaf.val.length + 3) / 4 = n; omega
  have hfmt_blocks : fmt.blocks = n := rfl
  let v := fmt.pack cube
  let v_nat : ℕ → FiatShamir.Blake3.Block := fun k =>
    if hk : k < fmt.blocks then v ⟨k, hk⟩ else v ⟨0, by omega⟩
  have hloop : hash_leaf_with_loop (keyOracle f) prior leaf counter num_blocks compression.IV 0#usize ⦃ q =>
        Drift.Table.play f
          (Raw.program (Tree.blocks fmt.iv (fmt.counter leaf_pos.val) fmt.blocks true v))
          l₀ = (Channel.log f l q.1, CompressionWords.digest q.2) ⦄ := by
    unfold hash_leaf_with_loop
    apply loop.spec_decr_nat
      (fun ((_, _, b_p) : List Key × CV × Usize) => n - b_p.val)
      (fun (l_p, cv_p, b_p) =>
        b_p.val ≤ n ∧
          Drift.Table.play f
            (Raw.program (Tree.blocks fmt.iv (fmt.counter leaf_pos.val) b_p.val
              (decide (b_p.val = n)) (fun i : Fin b_p.val => v_nat i.val)))
            l₀ = (Channel.log f l l_p, CompressionWords.digest cv_p))
    · rintro ⟨l_cur, cv_cur, b_idx⟩ ⟨hk_le, hplay_cur⟩
      have hcons_cur := Channel.consistent f consistent l_cur
      unfold hash_leaf_with_loop.body
      simp only []
      by_cases hlt : b_idx < num_blocks
      · have hk_lt : b_idx.val < n := by
          have hlt' : b_idx.val < num_blocks.val := hlt
          omega
        have hk_lt_fmt : b_idx.val < fmt.blocks := hk_lt
        rw [ite_eq_left hlt]
        step as ⟨start, hstart⟩
        step as ⟨iend0, hiend0⟩
        have hiend_le : iend0 ≤ Slice.len leaf := by change iend0.val ≤ leaf.val.length; omega
        rw [ite_eq_left hiend_le, bind_ok]
        step as ⟨sub, hsub_val, hsub_len⟩
        have hsub_len4 : sub.val.length = 4 := by
          have := congrArg List.length hsub_val
          simp [List.slice] at this; omega
        apply WP.spec_bind (f128_block_to_u32x16_eq sub hsub_len4)
        rintro ⟨m, blen⟩ ⟨hblen, hm_blk⟩
        dsimp only [uncurry]
        subst hblen
        have hch_start : CHUNK_START = ok 1#u32 := by unfold CHUNK_START; rfl
        have hch_end : CHUNK_END = ok 2#u32 := by unfold CHUNK_END; rfl
        have hfl0_step : (if b_idx = 0#usize then do let i2 ← CHUNK_START; ok (0#u32 ||| i2)
            else ok 0#u32) = ok (if b_idx.val = 0 then 1#u32 else 0#u32) := by
          by_cases hb0 : b_idx = 0#usize
          · have hb0' : b_idx.val = 0 := congrArg UScalar.val hb0
            rw [ite_eq_left hb0, ite_eq_left hb0', hch_start, bind_ok]; rfl
          · have hb0' : b_idx.val ≠ 0 := fun h => hb0 (UScalar.eq_of_val_eq h)
            rw [ite_eq_right hb0, ite_eq_right hb0']
        rw [hfl0_step, bind_ok]
        let fl0 : U32 := if b_idx.val = 0 then 1#u32 else 0#u32
        step as ⟨b_next, hb_next⟩
        have hfl1_step : (if b_next = num_blocks then do let i3 ← CHUNK_END; ok (fl0 ||| i3)
            else ok fl0) = ok (if b_idx.val + 1 = n then fl0 ||| 2#u32 else fl0) := by
          by_cases hbn : b_next = num_blocks
          · have hbn' : b_idx.val + 1 = n := by
              have := congrArg UScalar.val hbn
              omega
            rw [ite_eq_left hbn, ite_eq_left hbn', hch_end, bind_ok]
          · have hbn' : b_idx.val + 1 ≠ n := fun h => hbn (UScalar.eq_of_val_eq (by omega))
            rw [ite_eq_right hbn, ite_eq_right hbn']
        rw [hfl1_step, bind_ok]
        let fl1 : U32 := if b_idx.val + 1 = n then fl0 ||| 2#u32 else fl0
        dsimp only [keyOracle]
        rw [bind_ok]
        dsimp only [uncurry]
        apply (WP.spec_ok _).mpr
        simp only []
        have hk_next : b_next.val ≤ n := by omega
        have hv_nat_cur : v_nat b_idx.val = v ⟨b_idx.val, hk_lt_fmt⟩ := dite_eq_left hk_lt_fmt
        have hkey_eq : Framing.rawKey (cv_cur, m, counter, 64#u32, fl1) =
            (CompressionWords.digest cv_cur, v_nat b_idx.val, fmt.counter leaf_pos.val, 64,
              Commitment.Leaf.flags b_idx.val (decide (b_idx.val + 1 = n))) := by
          unfold Framing.rawKey
          dsimp only
          have hm_v : readBlock m = v_nat b_idx.val := by
            rw [hv_nat_cur, hm_blk]
            refine Eq.trans ?_ (pack_block_eq stage_id.bv width cube ⟨b_idx.val, hk_lt⟩).symm
            congr 1; funext j; congr 1
            simp [hsub_val, List.slice, hleaf, hstart, hiend0]
          have hctr_bv' : counter.bv = fmt.counter leaf_pos.val := hcounter_bv
          rw [hm_v, hctr_bv', leaf_flags_eq b_idx.val n fl0 rfl fl1 rfl]
          rfl
        let qk := Framing.rawKey (cv_cur, m, counter, 64#u32, fl1)
        refine ⟨hk_next, ?_, by omega⟩
        have hbn_eq : b_next.val = b_idx.val + 1 := hb_next
        rw [hbn_eq]
        dsimp only [Tree.blocks]
        rw [Front.chain_play]
        have hprev_fn : Fin.init (fun i : Fin (b_idx.val + 1) => v_nat i.val) =
            (fun i : Fin b_idx.val => v_nat i.val) := rfl
        have hdec_false : decide (b_idx.val = n) = false := decide_eq_false (by omega)
        rw [hdec_false] at hplay_cur
        rw [hprev_fn, hplay_cur]
        dsimp only [Fin.last]
        rw [← hkey_eq, Tree.compression, Sampling.ask f qk _ _ hcons_cur]
        simp only [Channel.log,List.foldl_append,List.foldl_cons,List.foldl_nil]
        change (Sampling.record f (Channel.log f l l_cur) qk, (f qk).1) =
          (Sampling.record f (Channel.log f l l_cur) qk, CompressionWords.digest (first (f qk)))
        rw [Framing.digest_first]
      · rw [ite_eq_right hlt]
        have heq : b_idx.val = fmt.blocks := by
          have hge' : num_blocks.val ≤ b_idx.val := le_of_not_gt hlt
          omega
        apply (WP.spec_ok _).mpr
        have hdec_true : decide (b_idx.val = n) = true := decide_eq_true (by omega)
        rw [hdec_true] at hplay_cur
        dsimp only
        rw [← hplay_cur]
        congr 2
        generalize hb : b_idx.val = m at hplay_cur heq
        subst heq
        congr 1
        funext i
        show v i = v_nat i.val
        dsimp only [v_nat]
        rw [dite_eq_left i.isLt]
    · exact ⟨Nat.zero_le n, congrArg (l₀, ·) digest_iv_eq.symm⟩
  apply WP.spec_bind hloop
  rintro ⟨l_end, cv_end⟩ hplay_end
  dsimp only [uncurry] at hplay_end ⊢
  apply WP.spec_bind (cv_to_bytes_eq cv_end)
  intro a ha
  apply (WP.spec_ok _).mpr
  rw [ha, ← hplay_end]

end Ironwood.Verifier.Rust.OuterMerkle
