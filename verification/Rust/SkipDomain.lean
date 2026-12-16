import Rust.Subfield
import Rust.Compare
import Boundary.InnerGame

/-! Discharge the concrete 64-point skip-domain test against `offGrid`. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.gf8 epoch_joinsplit.inner.skip
open Ironwood.Inner Ironwood.Commitment Ironwood.Verifier.Arithmetic
open Ironwood.Boundary.Simulator (offGrid)
open DriftLab Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem alpha8_word : word ALPHA_8 = monbijouAlpha8 := by
  unfold ALPHA_8 word evalWord monbijouAlpha8 monbijouAlpha8Nat
  rfl

private theorem word_inj {a b : U64} : word a = word b ↔ a = b := by
  constructor
  · intro h
    have h0 : word (a ^^^ b) = 0 := by
      rw [word, UScalar.val_xor, eval_xor]
      exact CharTwo.add_eq_zero.mpr h
    have e : gf64FromU64 (UInt64.ofBitVec (a ^^^ b).bv) = gf64FromU64 0 :=
      h0.trans gf64FromU64_zero.symm
    have z : a ^^^ b = 0#u64 :=
      UScalar.eq_of_val_eq (congrArg UInt64.toNat (gf64FromU64_injective e))
    have bv0 : a.bv ^^^ b.bv = 0 := congrArg UScalar.bv z
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.mp bv0))
  · rintro rfl; rfl

def phi8Aux (n : ℕ) : ℕ → GF64
  | 0 => 0
  | k + 1 => phi8Aux n k + if n.testBit k then monbijouAlpha8 ^ k else 0

theorem phi8Aux_sum (n : ℕ) :
    ∀ k : ℕ, phi8Aux n k = ∑ i : Fin k, if n.testBit i.val then monbijouAlpha8 ^ i.val else 0
  | 0 => by simp [phi8Aux]
  | k + 1 => by rw [phi8Aux, Fin.sum_univ_castSucc, phi8Aux_sum n k]; rfl

theorem phi8_eq (v : U8) :
    phi8_byte v ⦃ w => word w = phi8Aux v.val 8 ⦄ := by
  unfold phi8_byte phi8_byte_loop
  apply loop.spec_decr_nat (fun p => 8 - p.2.2.val)
    (fun p => p.2.2.val ≤ 8 ∧ word p.1 = phi8Aux v.val p.2.2.val ∧
      word p.2.1 = monbijouAlpha8 ^ p.2.2.val)
  · rintro ⟨acc, cur, bit⟩ ⟨le, hacc, hcur⟩
    dsimp only at le hacc hcur
    simp only [phi8_byte_loop.body]
    split
    · step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have test : (i1 != 0#u8) = true ↔ v.val.testBit bit.val = true := by
        simp only [bne_iff_ne, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        have z : i1 = 0#u8 ↔ i1.val = 0 :=
          ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
        simp only [ne_eq, z, hi1, UScalar.val_and]
        change ¬(i.val &&& 1) = 0 ↔ _
        rw [Nat.and_one_is_mod, hi, Nat.shiftRight_eq_div_pow]
        omega
      split
      · rename_i active
        step*
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [word, UScalar.val_xor, eval_xor, bit1_post, phi8Aux, ite_eq_left (test.mp active)]
          exact congrArg₂ (· + ·) hacc hcur
        · rw [cur1_post, hcur, alpha8_word, bit1_post, pow_succ]
      · rename_i inactive
        step*
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [bit1_post, phi8Aux, ite_eq_right (mt test.mpr inactive), add_zero, hacc]
        · rw [cur1_post, hcur, alpha8_word, bit1_post, pow_succ]
    · have last : bit.val = 8 := by scalar_tac
      simpa [last] using hacc
  · refine ⟨by decide, ?_, ?_⟩
    · simp [phi8Aux, word, evalWord]
    · simp [word, evalWord]

theorem lsbEquiv_testBit : ∀ (m : ℕ) (b : Fin m → Bool) (k : ℕ),
    (lsbEquiv m b).val.testBit k = if h : k < m then b ⟨k, h⟩ else false
  | 0, _, _ => by simp [lsbEquiv]
  | m + 1, b, 0 => by
    have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
    rw [dite_eq_left (Nat.zero_lt_succ m), h0]
    change ((if b 0 then 1 else 0) + 2 * (lsbEquiv m (fun j => b j.succ)).val).testBit 0 = b 0
    cases b 0 <;> simp [Nat.testBit_zero]
  | m + 1, b, k + 1 => by
    change ((if b 0 then 1 else 0) + 2 * (lsbEquiv m (fun j => b j.succ)).val).testBit (k + 1) = _
    have hdiv : ((if b 0 then 1 else 0) + 2 * (lsbEquiv m (fun j => b j.succ)).val) / 2 =
        (lsbEquiv m (fun j => b j.succ)).val := by
      cases b 0 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    rw [Nat.testBit_succ, hdiv, lsbEquiv_testBit m (fun j => b j.succ) k]
    by_cases hk : k < m
    · simp [hk, Nat.succ_lt_succ hk]
    · simp [hk, show ¬(k + 1 < m + 1) by omega]

theorem phi8_lane_gf64 (u : Fin 64) :
    phi8Aux u.val 8 = gf8ToGf64 (byteBasis.equivFun.symm (low ((lsbEquiv 6).symm u))) := by
  let b := (lsbEquiv 6).symm u
  have hu : (lsbEquiv 6 b).val = u.val := congrArg Fin.val ((lsbEquiv 6).apply_symm_apply u)
  rw [phi8Aux_sum, Module.Basis.equivFun_symm_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hbit : u.val.testBit i.val = if h : i.val < 6 then b ⟨i.val, h⟩ else false := by
    rw [← hu, lsbEquiv_testBit]
  have hbasis : gf8ToGf64 (byteBasis i) = monbijouAlpha8 ^ i.val := by
    rw [byteBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    have hgen : gf8PowerBasis.gen = monbijouX8 := AdjoinRoot.powerBasis_gen _
    rw [hgen, map_pow, gf8ToGf64_X8]
  rw [hbit]
  dsimp only [low, b]
  by_cases h6 : i.val < 6
  · simp only [h6, ↓reduceDIte]
    cases (lsbEquiv 6).symm u ⟨i.val, h6⟩ <;> simp [hbasis]
  · simp [h6]

theorem lane_eq (u : Fin 64) :
    LaneSkip.lane gf128Grid.nodes u = algebraMap GF64 GF128 (phi8Aux u.val 8) := by
  rw [phi8_lane_gf64]
  rfl

theorem pair_eq_embed (a b c : GF64) :
    Arithmetic.pair a b = algebraMap GF64 GF128 c ↔ a = c ∧ b = 0 := by
  have h : Arithmetic.pair a b = Arithmetic.pair c 0 ↔ Arithmetic.pair (a + c) b = 0 := by
    have sub : Arithmetic.pair a b + Arithmetic.pair c 0 = Arithmetic.pair (a + c) b := by
      simp only [Arithmetic.pair, map_add, map_zero, zero_mul, add_zero]
      ring
    rw [← CharTwo.add_eq_zero (a := Arithmetic.pair a b) (b := Arithmetic.pair c 0), sub]
  have hc : algebraMap GF64 GF128 c = Arithmetic.pair c 0 := by simp [Arithmetic.pair]
  rw [hc, h, pair_zero, CharTwo.add_eq_zero]

theorem skip_lanes_eq : SKIP_LANES ⦃ n => n = 64#usize ⦄ := by
  unfold SKIP_LANES SKIP_BITS
  have hbits : (6#usize).val < System.Platform.numBits := by
    rw [show (6#usize).val = 6 by rfl]
    rcases System.Platform.numBits_eq with h | h <;> omega
  step
  apply UScalar.eq_of_val_eq
  rcases System.Platform.numBits_eq with h | h <;> scalar_tac

theorem skip_domain_eq (z : F128) :
    is_in_skip_domain_s z ⦃ b => b = decide (¬offGrid z) ⦄ := by
  let lo : U64 := ⟨BitVec.ofFin (LaneCodec.halves z 0)⟩
  let hi : U64 := ⟨BitVec.ofFin (LaneCodec.halves z 1)⟩
  have repr : z = Arithmetic.pair (word lo) (word hi) := (halves_pair z).symm
  unfold is_in_skip_domain_s
  simp only [F128.hi, F128.lo, bind_ok]
  by_cases hhi : hi != 0#u64
  · rw [ite_eq_left hhi]
    apply (WP.spec_ok _).mpr
    have hne : hi ≠ 0#u64 := bne_iff_ne.mp hhi
    have hwhi : word hi ≠ 0 := fun h0 => hne ((word_inj (b := 0#u64)).mp (h0.trans gf64FromU64_zero.symm))
    have hoff : offGrid z := by
      intro u hzu
      rw [repr, lane_eq, pair_eq_embed] at hzu
      exact hwhi hzu.2
    simp [hoff]
  · rw [ite_eq_right hhi]
    have hhi0 : hi = 0#u64 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hhi)
    have hwhi : word hi = 0 := by rw [hhi0]; exact gf64FromU64_zero
    unfold is_in_skip_domain_s_loop
    apply loop.spec_decr_nat (fun k => 64 - k.val)
      (fun k => k.val ≤ 64 ∧ ∀ j : Fin 64, j.val < k.val → z ≠ LaneSkip.lane gf128Grid.nodes j)
    · intro k ⟨kle, hprev⟩
      simp only [is_in_skip_domain_s_loop.body]
      apply WP.spec_bind skip_lanes_eq
      rintro _ rfl
      split
      · rename_i klt
        have hk64 : k.val < 64 := by scalar_tac
        step as ⟨kb, hkb⟩
        have hkb_val : kb.val = k.val := by
          rw [hkb, UScalar.cast_val_eq]
          change k.val % 256 = k.val
          omega
        apply WP.spec_bind (phi8_eq kb)
        intro w hw
        have hmatch : w = lo ↔ z = LaneSkip.lane gf128Grid.nodes ⟨k.val, hk64⟩ := by
          rw [repr, lane_eq, pair_eq_embed, ← word_inj, hw, hkb_val, eq_comm (a := phi8Aux k.val 8)]
          exact ⟨fun h => ⟨h, hwhi⟩, And.left⟩
        split
        · rename_i eq
          apply (WP.spec_ok _).mpr
          have hit : ¬offGrid z := fun hoff => hoff ⟨k.val, hk64⟩ (hmatch.mp eq)
          simp [hit]
        · rename_i ne
          step*
          refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
          rw [u1_post] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hprev j hlt
          · have hj_eq : j = ⟨k.val, hk64⟩ := Fin.ext heq
            rw [hj_eq]
            exact mt hmatch.mpr ne
      · have k64 : k.val = 64 := by scalar_tac
        apply (WP.spec_ok _).mpr
        have hoff : offGrid z := fun j => hprev j (by omega)
        simp [hoff]
    · exact ⟨by decide, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

theorem skip_filter_eq {T0 : Type _} (inst : epoch_joinsplit.transcript.VerifierChannel T0)
    (z : F128) :
    (epoch_joinsplit.inner.replay.verify_inner_transcript.closure.Insts.CoreOpsFunctionFnTupleF128Bool
      inst).call () z ⦃ b => b = decide (offGrid z) ⦄ := by
  unfold epoch_joinsplit.inner.replay.verify_inner_transcript.closure.Insts.CoreOpsFunctionFnTupleF128Bool
  dsimp only [epoch_joinsplit.inner.replay.verify_inner_transcript.closure.Insts.CoreOpsFunctionFnTupleF128Bool.call]
  apply WP.spec_bind (skip_domain_eq z)
  intro b hb
  apply (WP.spec_ok _).mpr
  rw [hb]
  by_cases h : offGrid z <;> simp [h]

end Ironwood.Verifier.Rust.Native
