import Rust.InnerAlgebraic
import Ironwood.Privacy.Algebra.Order

/-! Correspondence of extracted bridge verification (`Batched::target`,
`Batched::eval_pads_and_helpers`, `verify_batch`,
`draw_mask_weights`, `read_and_observe_fields`, `read_and_observe_field`,
`read_and_draw_bounded`, `verify_crossing`) with `Crossing.game` and
end-to-end RSM2 composition with `Front.game`. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Bridge
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.codec
open epoch_joinsplit.transcript epoch_joinsplit.inner
open epoch_joinsplit.composition.bridge epoch_joinsplit.composition.layout
open epoch_joinsplit.outer epoch_joinsplit.outer.layout epoch_joinsplit.outer.exchange
open Ironwood.Inner Ironwood.Composition Ironwood.Privacy
open Ironwood.Boundary Ironwood.Boundary.Channel Ironwood.Boundary.FieldStream
open Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Verifier.Rust.Native Ironwood.Verifier.Rust.Driver
open Ironwood.Verifier.Rust.FieldTrial Ironwood.Verifier.Rust.EntryCodec
open Ironwood.Verifier.Rust.InnerAlgebraic
open Ironwood.Verifier.Rust.Framing (Stored nonceError compress bytes)
open Ironwood.Verifier.Rust.Positions (digest)
open Ironwood.Security (Game Digest Key)
open DriftLab Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

/-! ### Folded table lookup, `Batched::target`, `Batched::eval_pads_and_helpers`, `eval_mask_terminal` -/

def foldedValue (h eq : List F128) (e addr : ℕ) : F128 :=
  (h[addr / 2 ^ e]?.getD 0) * (eq[addr % 2 ^ e]?.getD 0)

theorem folded_at_eq (h eq : Slice F128) (e mask addr : Usize)
    (he : e.val < UScalarTy.Usize.numBits)
    (hmask : mask.val = 2 ^ e.val - 1)
    (heq_len : 2 ^ e.val ≤ eq.val.length)
    (haddr : addr.val < h.val.length * 2 ^ e.val) :
    folded_at h eq e mask addr ⦃ v => v = foldedValue h.val eq.val e.val addr.val ⦄ := by
  unfold folded_at
  step as ⟨hi_idx, hhi_idx⟩
  have hhi_val : hi_idx.val = addr.val / 2 ^ e.val := by
    rw [hhi_idx, Nat.shiftRight_eq_div_pow]
  have hdiv_lt : hi_idx.val < h.val.length := by
    rw [hhi_val]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact haddr)
  step as ⟨fh, hfh⟩
  step as ⟨lo_idx, hlo_idx⟩
  have hlo_val : lo_idx.val = addr.val % 2 ^ e.val := by
    rw [hlo_idx, UScalar.val_and, hmask]
    exact Nat.and_two_pow_sub_one_eq_mod addr.val e.val
  have hmod_lt : lo_idx.val < eq.val.length := by
    rw [hlo_val]
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos e.val)) heq_len
  step as ⟨feq, hfeq⟩
  apply WP.spec_mono (tower_mul fh feq)
  intro out hout
  rw [hout, hfh, hfeq, foldedValue, ← hhi_val, ← hlo_val,
    List.getElem?_eq_getElem hdiv_lt, List.getElem?_eq_getElem hmod_lt,
    Option.getD_some, Option.getD_some]

theorem batched_target_eq (self : Batched) :
    Batched.target self ⦃ t =>
      t = self.base.target + self.responses.x ^ 2 +
        self.a * self.responses.x + self.d * self.responses.y ⦄ := by
  unfold Batched.target
  apply WP.spec_bind (sq_eq self.responses.x)
  intro f hf
  simp only [xor_eq, bind_ok]
  apply WP.spec_bind (tower_mul self.a self.responses.x)
  intro f2 hf2
  apply WP.spec_bind (tower_mul self.d self.responses.y)
  intro f4 hf4
  apply (WP.spec_ok _).mpr
  rw [hf, hf2, hf4]

def padsAndHelpersValue (self : Batched) (layout : CompositionLayout) (h eq : List F128) : F128 :=
  let eval := foldedValue h eq layout.log_block_size.val
  let padA := (self.base.l_a + self.d * self.base.lambda) * eval layout.addr_pad_a.val
  let padB := (self.base.l_b + self.responses.y) * eval layout.addr_pad_b.val
  let frob := (List.range 7).foldl (fun acc i =>
    acc + ((self.base.rho.val[i]?.getD 0) + self.a * (self.base.roots.val[i]?.getD 0)) *
      eval (layout.addr_pad_frob.val[i]?.getD 0#usize).val) 0
  let helpers :=
    (self.a * self.u) * eval (layout.helpers.val[0]?.getD 0#usize).val +
    (self.d * self.u ^ 2) * eval (layout.helpers.val[1]?.getD 0#usize).val +
    (self.u ^ 2) * eval (layout.helpers.val[2]?.getD 0#usize).val
  let skip := (List.range 63).foldl (fun acc i =>
    acc + (self.base.l_skip.val[i]?.getD 0) *
      eval (layout.addr_pad_skip.val[i]?.getD 0#usize).val) 0
  let sc := (List.zip layout.addr_pad_sumcheck.val self.base.l_sumcheck.val).foldl
    (fun acc p => acc + p.2.1 * eval p.1.1.val + p.2.2 * eval p.1.2.val) 0
  padA + padB + frob + helpers + skip + sc

structure ValidFoldedLayout (layout : CompositionLayout) (hLen eqLen : ℕ) : Prop where
  log_lt : layout.log_block_size.val < UScalarTy.Usize.numBits
  block_fit : 2 ^ layout.log_block_size.val ≤ Usize.max
  eq_fit : 2 ^ layout.log_block_size.val ≤ eqLen
  pad_a : layout.addr_pad_a.val < hLen * 2 ^ layout.log_block_size.val
  pad_b : layout.addr_pad_b.val < hLen * 2 ^ layout.log_block_size.val
  frob : ∀ a ∈ layout.addr_pad_frob.val, a.val < hLen * 2 ^ layout.log_block_size.val
  helpers : ∀ a ∈ layout.helpers.val, a.val < hLen * 2 ^ layout.log_block_size.val
  skip : ∀ a ∈ layout.addr_pad_skip.val, a.val < hLen * 2 ^ layout.log_block_size.val
  sumcheck : ∀ p ∈ layout.addr_pad_sumcheck.val,
    p.1.val < hLen * 2 ^ layout.log_block_size.val ∧
    p.2.val < hLen * 2 ^ layout.log_block_size.val

theorem batched_eval_pads_and_helpers_eq (self : Batched) (layout : CompositionLayout)
    (h eq : Slice F128)
    (hv : ValidFoldedLayout layout h.val.length eq.val.length)
    (hsc_len : layout.addr_pad_sumcheck.val.length = self.base.l_sumcheck.val.length) :
    Batched.eval_pads_and_helpers self layout h eq ⦃ v =>
      v = padsAndHelpersValue self layout h.val eq.val ⦄ := by
  let e := layout.log_block_size
  let eval := foldedValue h.val eq.val e.val
  have he_lt : e.val < UScalarTy.Usize.numBits := hv.log_lt
  have hpow_pos : 1 ≤ 2 ^ e.val := Nat.one_le_two_pow
  have hpow_sz : 2 ^ e.val < Usize.size := lt_of_le_of_lt hv.block_fit (by scalar_tac)
  unfold Batched.eval_pads_and_helpers
  step as ⟨blk, hblk⟩
  have hblk_val : blk.val = 2 ^ e.val := by
    rw [hblk, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt hpow_sz
  step as ⟨mask, hmask⟩
  have hmask_val : mask.val = 2 ^ e.val - 1 := by rw [hmask, hblk_val]
  apply WP.spec_bind Native.empty
  intro sum0 hsum0
  apply WP.spec_bind (sq_eq self.u)
  intro u2 hu2
  apply WP.spec_bind (tower_mul self.d self.base.lambda)
  intro dlam hdlam
  simp only [xor_eq, bind_ok]
  apply WP.spec_bind (folded_at_eq h eq e mask layout.addr_pad_a he_lt hmask_val hv.eq_fit hv.pad_a)
  intro fa hfa
  apply WP.spec_bind (Native.mac hsum0 (self.base.l_a + dlam) fa)
  intro sum1 hsum1
  rw [zero_add, hdlam, hfa] at hsum1
  apply WP.spec_bind (folded_at_eq h eq e mask layout.addr_pad_b he_lt hmask_val hv.eq_fit hv.pad_b)
  intro fb hfb
  apply WP.spec_bind (Native.mac hsum1 (self.base.l_b + self.responses.y) fb)
  intro sum2 hsum2
  rw [hfb] at hsum2
  let baseAB := (self.base.l_a + self.d * self.base.lambda) * eval layout.addr_pad_a.val +
    (self.base.l_b + self.responses.y) * eval layout.addr_pad_b.val
  let frobStep := fun acc (i : ℕ) =>
    acc + ((self.base.rho.val[i]?.getD 0) + self.a * (self.base.roots.val[i]?.getD 0)) *
      eval (layout.addr_pad_frob.val[i]?.getD 0#usize).val
  have hloop0 : Batched.eval_pads_and_helpers_loop0 self.a layout.addr_pad_frob h eq e mask
      sum2 self.base.rho self.base.roots 0#usize ⦃ sum3 =>
      Native.Represents sum3 (baseAB + (List.range 7).foldl frobStep 0) ⦄ := by
    unfold Batched.eval_pads_and_helpers_loop0
    apply loop.spec_decr_nat (fun p => 7 - p.2.val)
      (fun p => p.2.val ≤ 7 ∧
        Native.Represents p.1 (baseAB + (List.range p.2.val).foldl frobStep 0))
    · rintro ⟨acc, i⟩ ⟨hle, hacc⟩
      dsimp only at hle hacc
      simp only [Batched.eval_pads_and_helpers_loop0.body, FROB_ROUNDS]
      split
      · have hi : i.val < 7 := by scalar_tac
        step as ⟨rho_i, hrho_i⟩
        step as ⟨root_i, hroot_i⟩
        apply WP.spec_bind (tower_mul self.a root_i)
        intro aroot haroot
        simp only [xor_eq, bind_ok]
        step as ⟨addr_i, haddr_i⟩
        have haddr_bound : addr_i.val < h.val.length * 2 ^ e.val :=
          hv.frob addr_i (haddr_i ▸ List.getElem_mem (by rw [layout.addr_pad_frob.property]; exact hi))
        apply WP.spec_bind (folded_at_eq h eq e mask addr_i he_lt hmask_val hv.eq_fit haddr_bound)
        intro fv hfv
        apply WP.spec_bind (Native.mac hacc (rho_i + aroot) fv)
        intro acc1 hacc1
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hget1 : self.base.rho.val[i.val]?.getD 0 = rho_i := by
          rw [List.getElem?_eq_getElem (by rw [self.base.rho.property]; exact hi), Option.getD_some, hrho_i]
        have hget2 : self.base.roots.val[i.val]?.getD 0 = root_i := by
          rw [List.getElem?_eq_getElem (by rw [self.base.roots.property]; exact hi), Option.getD_some, hroot_i]
        have hget3 : layout.addr_pad_frob.val[i.val]?.getD 0#usize = addr_i := by
          rw [List.getElem?_eq_getElem (by rw [layout.addr_pad_frob.property]; exact hi), Option.getD_some, haddr_i]
        have hnext : baseAB + (List.range i2.val).foldl frobStep 0 =
            baseAB + (List.range i.val).foldl frobStep 0 + (rho_i + aroot) * fv := by
          rw [hi2, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [frobStep]
          rw [hget1, hget2, hget3, haroot, hfv]
          ring
        rwa [hnext]
      · have hi7 : i.val = 7 := by scalar_tac
        apply (WP.spec_ok _).mpr
        simpa [hi7] using hacc
    · dsimp only
      refine ⟨by decide, ?_⟩
      simpa using hsum2
  apply WP.spec_bind hloop0
  intro sum3 hsum3
  apply WP.spec_bind (tower_mul self.a self.u)
  intro au hau
  apply WP.spec_bind (tower_mul self.d u2)
  intro du2 hdu2
  let hwArr := Array.make 3#usize [au, du2, u2]
  let baseFrob := baseAB + (List.range 7).foldl frobStep 0
  let helperStep := fun acc (i : ℕ) =>
    acc + (hwArr.val[i]?.getD 0) * eval (layout.helpers.val[i]?.getD 0#usize).val
  have hloop1 : Batched.eval_pads_and_helpers_loop1 layout.helpers h eq e mask sum3 hwArr 0#usize ⦃ sum4 =>
      Native.Represents sum4 (baseFrob +
        ((self.a * self.u) * eval (layout.helpers.val[0]?.getD 0#usize).val +
         (self.d * self.u ^ 2) * eval (layout.helpers.val[1]?.getD 0#usize).val +
         (self.u ^ 2) * eval (layout.helpers.val[2]?.getD 0#usize).val)) ⦄ := by
    unfold Batched.eval_pads_and_helpers_loop1
    apply loop.spec_decr_nat (fun p => 3 - p.2.val)
      (fun p => p.2.val ≤ 3 ∧
        Native.Represents p.1 (baseFrob + (List.range p.2.val).foldl helperStep 0))
    · rintro ⟨acc, i⟩ ⟨hle, hacc⟩
      dsimp only at hle hacc
      simp only [Batched.eval_pads_and_helpers_loop1.body]
      split
      · have hi : i.val < 3 := by scalar_tac
        step as ⟨wi, hwi⟩
        step as ⟨addr_i, haddr_i⟩
        have haddr_bound : addr_i.val < h.val.length * 2 ^ e.val :=
          hv.helpers addr_i (haddr_i ▸ List.getElem_mem (by rw [layout.helpers.property]; exact hi))
        apply WP.spec_bind (folded_at_eq h eq e mask addr_i he_lt hmask_val hv.eq_fit haddr_bound)
        intro fv hfv
        apply WP.spec_bind (Native.mac hacc wi fv)
        intro acc1 hacc1
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hget1 : hwArr.val[i.val]?.getD 0 = wi := by
          rw [List.getElem?_eq_getElem (by rw [hwArr.property]; exact hi), Option.getD_some, hwi]
        have hget2 : layout.helpers.val[i.val]?.getD 0#usize = addr_i := by
          rw [List.getElem?_eq_getElem (by rw [layout.helpers.property]; exact hi), Option.getD_some, haddr_i]
        have hnext : baseFrob + (List.range i2.val).foldl helperStep 0 =
            baseFrob + (List.range i.val).foldl helperStep 0 + wi * fv := by
          rw [hi2, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [helperStep]
          rw [hget1, hget2, hfv]
          ring
        rwa [hnext]
      · have hi3 : i.val = 3 := by scalar_tac
        apply (WP.spec_ok _).mpr
        rw [hi3] at hacc
        have hrange3 : (List.range 3).foldl helperStep 0 =
            (self.a * self.u) * eval (layout.helpers.val[0]?.getD 0#usize).val +
            (self.d * self.u ^ 2) * eval (layout.helpers.val[1]?.getD 0#usize).val +
            (self.u ^ 2) * eval (layout.helpers.val[2]?.getD 0#usize).val := by
          have hr : List.range 3 = [0, 1, 2] := rfl
          have hw0 : hwArr.val[0]?.getD 0 = au := rfl
          have hw1 : hwArr.val[1]?.getD 0 = du2 := rfl
          have hw2 : hwArr.val[2]?.getD 0 = u2 := rfl
          rw [hr]
          dsimp only [List.foldl, helperStep]
          rw [hw0, hw1, hw2, zero_add, hau, hdu2, hu2]
        rwa [hrange3] at hacc
    · dsimp only
      refine ⟨by decide, ?_⟩
      simpa using hsum3
  apply WP.spec_bind hloop1
  intro sum4 hsum4
  let baseHelpers := baseFrob +
    ((self.a * self.u) * eval (layout.helpers.val[0]?.getD 0#usize).val +
     (self.d * self.u ^ 2) * eval (layout.helpers.val[1]?.getD 0#usize).val +
     (self.u ^ 2) * eval (layout.helpers.val[2]?.getD 0#usize).val)
  let skipStep := fun acc (i : ℕ) =>
    acc + (self.base.l_skip.val[i]?.getD 0) * eval (layout.addr_pad_skip.val[i]?.getD 0#usize).val
  have hloop2 : Batched.eval_pads_and_helpers_loop2 layout.addr_pad_skip h eq e mask
      sum4 self.base.l_skip 0#usize ⦃ sum5 =>
      Native.Represents sum5 (baseHelpers + (List.range 63).foldl skipStep 0) ⦄ := by
    unfold Batched.eval_pads_and_helpers_loop2
    apply loop.spec_decr_nat (fun p => 63 - p.2.val)
      (fun p => p.2.val ≤ 63 ∧
        Native.Represents p.1 (baseHelpers + (List.range p.2.val).foldl skipStep 0))
    · rintro ⟨acc, i⟩ ⟨hle, hacc⟩
      dsimp only at hle hacc
      simp only [Batched.eval_pads_and_helpers_loop2.body]
      apply WP.spec_bind skip_lanes_eq
      rintro _ rfl
      step as ⟨lim, hlim⟩
      split
      · have hi : i.val < 63 := by scalar_tac
        step as ⟨wi, hwi⟩
        step as ⟨addr_i, haddr_i⟩
        have haddr_bound : addr_i.val < h.val.length * 2 ^ e.val :=
          hv.skip addr_i (haddr_i ▸ List.getElem_mem (by rw [layout.addr_pad_skip.property]; exact hi))
        apply WP.spec_bind (folded_at_eq h eq e mask addr_i he_lt hmask_val hv.eq_fit haddr_bound)
        intro fv hfv
        apply WP.spec_bind (Native.mac hacc wi fv)
        intro acc1 hacc1
        step as ⟨i4, hi4⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hget1 : self.base.l_skip.val[i.val]?.getD 0 = wi := by
          rw [List.getElem?_eq_getElem (by rw [self.base.l_skip.property]; exact hi), Option.getD_some, hwi]
        have hget2 : layout.addr_pad_skip.val[i.val]?.getD 0#usize = addr_i := by
          rw [List.getElem?_eq_getElem (by rw [layout.addr_pad_skip.property]; exact hi), Option.getD_some, haddr_i]
        have hnext : baseHelpers + (List.range i4.val).foldl skipStep 0 =
            baseHelpers + (List.range i.val).foldl skipStep 0 + wi * fv := by
          rw [hi4, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [skipStep]
          rw [hget1, hget2, hfv]
          ring
        rwa [hnext]
      · have hi63 : i.val = 63 := by scalar_tac
        apply (WP.spec_ok _).mpr
        simpa [hi63] using hacc
    · dsimp only
      refine ⟨by decide, ?_⟩
      simpa [baseHelpers] using hsum4
  apply WP.spec_bind hloop2
  intro sum5 hsum5
  have hvec_len_eq : alloc.vec.Vec.len layout.addr_pad_sumcheck = alloc.vec.Vec.len self.base.l_sumcheck :=
    UScalar.eq_of_val_eq hsc_len
  rw [hvec_len_eq]
  simp only [massert, ↓reduceIte, bind_ok]
  let n := layout.addr_pad_sumcheck.val.length
  let baseSkip := baseHelpers + (List.range 63).foldl skipStep 0
  let scPairs := List.zip layout.addr_pad_sumcheck.val self.base.l_sumcheck.val
  let scStep := fun acc (p : (Usize × Usize) × (F128 × F128)) =>
    acc + p.2.1 * eval p.1.1.val + p.2.2 * eval p.1.2.val
  have hscPairs_len : scPairs.length = n := by simp [scPairs, n, hsc_len]
  have hloop3 : Batched.eval_pads_and_helpers_loop3 layout.addr_pad_sumcheck h eq e mask
      sum5 self.base.l_sumcheck 0#usize ⦃ sum6 =>
      Native.Represents sum6 (baseSkip + scPairs.foldl scStep 0) ⦄ := by
    unfold Batched.eval_pads_and_helpers_loop3
    apply loop.spec_decr_nat (fun p => n - p.2.val)
      (fun p => p.2.val ≤ n ∧
        Native.Represents p.1 (baseSkip + (scPairs.take p.2.val).foldl scStep 0))
    · rintro ⟨acc, i⟩ ⟨hle, hacc⟩
      dsimp only at hle hacc
      simp only [Batched.eval_pads_and_helpers_loop3.body]
      split
      · have hi : i.val < n := by scalar_tac
        step as ⟨a1, a2, ha_pair⟩
        step as ⟨w1, w2, hw_pair⟩
        have hp_mem : (a1, a2) ∈ layout.addr_pad_sumcheck.val :=
          ha_pair ▸ List.getElem_mem hi
        obtain ⟨ha1_lt, ha2_lt⟩ := hv.sumcheck (a1, a2) hp_mem
        apply WP.spec_bind (folded_at_eq h eq e mask a1 he_lt hmask_val hv.eq_fit ha1_lt)
        intro fv1 hfv1
        apply WP.spec_bind (Native.mac hacc w1 fv1)
        intro acc1 hacc1
        apply WP.spec_bind (folded_at_eq h eq e mask a2 he_lt hmask_val hv.eq_fit ha2_lt)
        intro fv2 hfv2
        apply WP.spec_bind (Native.mac hacc1 w2 fv2)
        intro acc2 hacc2
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have htake : scPairs.take i2.val = scPairs.take i.val ++ [((a1, a2), (w1, w2))] := by
          rw [hi2, List.take_succ_eq_append_getElem (by omega)]
          dsimp only [scPairs]
          rw [List.getElem_zip, ← ha_pair, ← hw_pair]
        have hnext : baseSkip + (scPairs.take i2.val).foldl scStep 0 =
            baseSkip + (scPairs.take i.val).foldl scStep 0 + w1 * fv1 + w2 * fv2 := by
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [scStep]
          rw [hfv1, hfv2]
          ring
        rwa [hnext]
      · have hin : i.val = n := by scalar_tac
        apply (WP.spec_ok _).mpr
        rw [hin, List.take_of_length_le (by omega)] at hacc
        exact hacc
    · dsimp only
      refine ⟨Nat.zero_le _, ?_⟩
      simpa using hsum5
  apply WP.spec_bind hloop3
  intro sum6 hsum6
  apply WP.spec_mono (Native.finish hsum6)
  intro out hout
  rw [hout, padsAndHelpersValue]

/-! ### Reusable `outer::exchange` specs on `Driver.methods` -/

theorem channel_error_msg_eq (e : ChannelError) :
    ∃ s, channel_error_msg e = ok s := by
  cases e <;> exact ⟨_, rfl⟩

theorem read_and_observe_fields_eq (f : Channel.Table) (r : WireReader) (ch : Live) (n : Usize)
    (hpos : r.pos.val ≤ r.bytes.val.length)
    {s : Channel.State} (hstored : Stored s ch.channel) (hpend : ch.pending = s.calls) :
    read_and_observe_fields (methods f) r ch n ⦃ res =>
      if r.pos.val + 16 * n.val ≤ r.bytes.val.length then
        ∃ v, res.1 = .Ok v ∧ v.val = Fields.decode r n.val ∧
          res.2.1.bytes = r.bytes ∧ res.2.1.pos.val = r.pos.val + 16 * n.val ∧
          let s' := Channel.absorb f s (Entry.fields (Fields.decode r n.val))
          Stored s' res.2.2.channel ∧ res.2.2.pending = s'.calls ∧ res.2.2.history = ch.history
      else
        res.1 = .Err (toStr "unexpected EOF in proof") ∧ res.2.2 = ch ⦄ := by
  unfold read_and_observe_fields
  have hzero_loop : read_and_observe_fields_loop n (alloc.vec.Vec.with_capacity F128 n) 0#usize ⦃ v1 =>
      v1.val.length = n.val ⦄ := by
    unfold read_and_observe_fields_loop
    apply loop.spec_decr_nat (fun p => n.val - p.2.val)
      (fun p => p.2.val ≤ n.val ∧ p.1.val.length = p.2.val)
    · rintro ⟨vec, i⟩ ⟨hle, hlen⟩
      dsimp only at hle hlen
      simp only [read_and_observe_fields_loop.body, F128.ZERO, bind_ok]
      split
      · step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [v1_post, List.length_append, List.length_singleton, hlen, i1_post]
      · have hi : i.val = n.val := by scalar_tac
        simp [spec_ok, hlen, hi]
    · dsimp only
      simp [alloc.vec.Vec.with_capacity]
  apply WP.spec_bind hzero_loop
  intro v1 hv1_len
  have hsl_len : v1.slice.val.length = n.val := hv1_len
  rw [show Std.lift (alloc.vec.Vec.deref_mut v1) =
    ok (v1.slice, fun s => ({ slice := s } : alloc.vec.Vec F128)) from rfl, bind_ok]
  change (do
    let (b, reader1, s1) ← read_fields r v1.slice
    if b = true then
      let v2 : alloc.vec.Vec F128 := { slice := s1 }
      let s2 := alloc.vec.Vec.deref v2
      let channel1 ← (methods f).observe_slice ch s2
      ok ((core.result.Result.Ok v2 : core.result.Result (alloc.vec.Vec F128) Str), reader1, channel1)
    else
      ok (core.result.Result.Err (toStr "unexpected EOF in proof"), reader1, ch)) ⦃ _ ⦄
  apply WP.spec_bind (Fields.read_eq r v1.slice hpos)
  rintro ⟨b, r1, s1⟩ hread
  dsimp only at hread
  rw [hsl_len] at hread
  by_cases hfit : r.pos.val + 16 * n.val ≤ r.bytes.val.length
  · rw [ite_eq_left hfit] at hread
    obtain ⟨rfl, hr1_b, hr1_p, hs1_val⟩ := hread
    let v2 : alloc.vec.Vec F128 := { slice := s1 }
    have hv2_val : v2.val = Fields.decode r n.val := hs1_val
    have hobs : (methods f).observe_slice ch (alloc.vec.Vec.deref v2) ⦃ ch1 =>
        let s' := Channel.absorb f s (Entry.fields (Fields.decode r n.val))
        Stored s' ch1.channel ∧ ch1.pending = s'.calls ∧ ch1.history = ch.history ⦄ := by
      unfold methods Driver.observe
      dsimp only
      rw [hpend]
      apply WP.spec_bind (Framing.fields_loop f hstored (alloc.vec.Vec.deref v2))
      rintro ⟨c1, cs1⟩ ⟨hst1, hcs1⟩
      have hderef : (alloc.vec.Vec.deref v2).val = Fields.decode r n.val := by
        simpa [alloc.vec.Vec.deref] using hv2_val
      rw [hderef] at hst1 hcs1
      exact (WP.spec_ok _).mpr ⟨hst1, hcs1, rfl⟩
    change (do
      let channel1 ← (methods f).observe_slice ch (alloc.vec.Vec.deref v2)
      ok ((core.result.Result.Ok v2 : core.result.Result (alloc.vec.Vec F128) Str), r1, channel1)) ⦃ _ ⦄
    apply WP.spec_bind hobs
    rintro ch1 ⟨hst1, hp1, hh1⟩
    apply (WP.spec_ok _).mpr
    rw [ite_eq_left hfit]
    exact ⟨v2, rfl, hv2_val, hr1_b, hr1_p, hst1, hp1, hh1⟩
  · rw [ite_eq_right hfit] at hread
    have hb_false : b = false := congrArg Prod.fst hread
    subst hb_false
    change ok ((core.result.Result.Err (toStr "unexpected EOF in proof") :
      core.result.Result (alloc.vec.Vec F128) Str), r1, ch) ⦃ _ ⦄
    apply (WP.spec_ok _).mpr
    rw [ite_eq_right hfit]
    exact ⟨rfl, rfl⟩

theorem read_and_observe_field_eq (f : Channel.Table) (r : WireReader) (ch : Live)
    (hpos : r.pos.val ≤ r.bytes.val.length)
    {s : Channel.State} (hstored : Stored s ch.channel) (hpend : ch.pending = s.calls) :
    read_and_observe_field (methods f) r ch ⦃ res =>
      if r.pos.val + 16 ≤ r.bytes.val.length then
        let x := Fields.field r.bytes.val r.pos.val
        let s' := Channel.absorb f s (Entry.fields [x])
        res.1 = .Ok x ∧
        res.2.1.bytes = r.bytes ∧ res.2.1.pos.val = r.pos.val + 16 ∧
        Stored s' res.2.2.channel ∧ res.2.2.pending = s'.calls ∧ res.2.2.history = ch.history
      else
        res.1 = .Err (toStr "unexpected EOF in proof") ∧ res.2.2 = ch ⦄ := by
  unfold read_and_observe_field
  simp only [F128.ZERO, bind_ok]
  step as ⟨sl, back, hsl, hback⟩
  have hsl_len : sl.val.length = 1 := by
    rw [hsl]
    rfl
  apply WP.spec_bind (Fields.read_eq r sl hpos)
  rintro ⟨b, r1, s1⟩ hread
  dsimp only at hread
  rw [hsl_len, Nat.mul_one] at hread
  by_cases hfit : r.pos.val + 16 ≤ r.bytes.val.length
  · rw [ite_eq_left hfit] at hread
    obtain ⟨rfl, hr1_b, hr1_p, hs1_val⟩ := hread
    have hdec1 : Fields.decode r 1 = [Fields.field r.bytes.val r.pos.val] := by
      simp [Fields.decode]
    rw [hdec1] at hs1_val
    have hs1_len1 : s1.val.length = 1 := by rw [hs1_val]; rfl
    have hbuf1_val : (back s1).val = [Fields.field r.bytes.val r.pos.val] := by
      rw [hback, Array.from_slice_val _ _ hs1_len1, hs1_val]
    change (do
      let s2 ← Std.lift (back s1).to_slice
      let channel1 ← (methods f).observe_slice ch s2
      let f1 ← (back s1).index_usize 0#usize
      ok ((core.result.Result.Ok f1 : core.result.Result F128 Str), r1, channel1)) ⦃ _ ⦄
    step as ⟨s2, hs2⟩
    have hs2_val : s2.val = [Fields.field r.bytes.val r.pos.val] := by
      rw [hs2, Array.val_to_slice, hbuf1_val]
    have hobs : (methods f).observe_slice ch s2 ⦃ ch1 =>
        let s' := Channel.absorb f s (Entry.fields [Fields.field r.bytes.val r.pos.val])
        Stored s' ch1.channel ∧ ch1.pending = s'.calls ∧ ch1.history = ch.history ⦄ := by
      unfold methods Driver.observe
      dsimp only
      rw [hpend]
      apply WP.spec_bind (Framing.fields_loop f hstored s2)
      rintro ⟨c1, cs1⟩ ⟨hst1, hcs1⟩
      rw [hs2_val] at hst1 hcs1
      exact (WP.spec_ok _).mpr ⟨hst1, hcs1, rfl⟩
    apply WP.spec_bind hobs
    rintro ch1 ⟨hst1, hp1, hh1⟩
    step as ⟨f1, hf1⟩
    have hf1_eq : f1 = Fields.field r.bytes.val r.pos.val := by
      have h1 : ([Fields.field r.bytes.val r.pos.val] : List F128)[0]? = some f1 := by
        rw [← hbuf1_val, List.getElem?_eq_getElem (by rw [hbuf1_val]; exact Nat.zero_lt_succ 0), hf1]
      exact Option.some.inj h1.symm
    rw [ite_eq_left hfit]
    exact ⟨congrArg core.result.Result.Ok hf1_eq, hr1_b, hr1_p, hst1, hp1, hh1⟩
  · rw [ite_eq_right hfit] at hread
    have hb_false : b = false := congrArg Prod.fst hread
    subst hb_false
    change ok ((core.result.Result.Err (toStr "unexpected EOF in proof") :
      core.result.Result F128 Str), r1, ch) ⦃ _ ⦄
    apply (WP.spec_ok _).mpr
    rw [ite_eq_right hfit]
    exact ⟨rfl, rfl⟩

theorem read_and_draw_bounded_two_eq (f : Channel.Table) (r : WireReader) (ch : Live)
    (hfit_r : r.pos.val + 2 ≤ r.bytes.val.length)
    {s : Channel.State} (hstored : Stored s ch.channel) (hpend : ch.pending = s.calls)
    (hcons : Sampling.Consistent f ch.history)
    (bits : U32) (hpos_bits : bits > 0#u32) (hle_bits : bits.val ≤ 64)
    (count : Usize) (bound : U64)
    (m : ℕ) (hsmall : m + 1 < 2 ^ 64)
    (hfit : count.val * 2 ≤ 3 + m * 8)
    (hcount : FieldTrial.count true count.val = m + 1) :
    read_and_draw_bounded (methods f) r ch bits count 2#usize bound ⦃ res =>
      res.2.1.bytes = r.bytes ∧ res.2.1.pos.val = r.pos.val + 2 ∧
      let nv := nonceAt r.bytes.val r.pos.val
      if nv ≥ bound.val then
        (∃ msg, res.1 = .Err msg) ∧ res.2.2.history = Channel.log f ch.history s.calls
      else
        let t := Channel.prepare f s bits.val
        let b := Channel.block t bits.val (BitVec.ofNat 64 nv)
        let z := stream f b m
        if (Verifier.Query.eight (z 0) 7).val < 2 ^ (64 - bits.val) then
          ∃ v, res.1 = .Ok v ∧
            v.val = List.ofFn (FieldTrial.output true z count hfit) ∧
            Driver.Valid f res.2.2 ∧
            Driver.cv res.2.2 = (z 0).1 ∧
            res.2.2.history = recorded f (Channel.log f ch.history t.calls) b m
        else
          (∃ msg, res.1 = .Err msg) ∧
            res.2.2.history = recorded f (Channel.log f ch.history t.calls) b 0 ⦄ := by
  let cl := read_and_draw_bounded.closure.Insts.CoreOpsFunctionFnTupleShared3SliceF128Bool (methods f)
  unfold read_and_draw_bounded
  apply WP.spec_bind (EntryCodec.read_two r hfit_r)
  rintro ⟨nr, r1⟩ ⟨val, rfl, hval, hr1_b, hr1_p⟩
  dsimp only at hr1_b hr1_p
  have hw_true : decide (bits > 0#u32) = true := decide_eq_true hpos_bits
  have hfit' : count.val * 2 ≤ FieldStream.front (decide (bits > 0#u32)) + m * 8 := by
    rw [hw_true]; exact hfit
  have hmany : (methods f).verify_and_sample_filtered_vec cl ch val bits bound count () ⦃ pair =>
      ∃ resp, pair = Driver.finish f ch.history resp ∧
        FieldTrial.outcome f (fun _ => true) s val bound bits count m hfit' resp ⦄ := by
    unfold methods Driver.many
    dsimp only
    rw [hpend]
    apply WP.spec_bind (FieldTrial.channel_eq f cl () (fun _ => true) count
      (fun _ _ => rfl) hstored val bound bits hle_bits m hsmall hfit')
    intro resp hresp
    exact (WP.spec_ok _).mpr ⟨resp, rfl, hresp⟩
  change (do
    let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok val : core.result.Result U64 Str)
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val => do
      let (r1_res, channel1) ← (methods f).verify_and_sample_filtered_vec cl ch val bits bound count ()
      match r1_res with
      | core.result.Result.Ok v =>
        ok ((core.result.Result.Ok v : core.result.Result (alloc.vec.Vec F128) Str), r1, channel1)
      | core.result.Result.Err e => do
        let s ← channel_error_msg e
        ok ((core.result.Result.Err s : core.result.Result (alloc.vec.Vec F128) Str), r1, channel1)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r1_err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec F128) (core.convert.FromSame Str) residual
      ok (r1_err, r1, ch)) ⦃ _ ⦄
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind hmany
  rintro ⟨r1_res, channel1⟩ ⟨⟨res0, ch_out, k1, k2⟩, hfin, hresp⟩
  injection hfin with hr1_eq hch1_eq
  subst hr1_eq hch1_eq
  unfold FieldTrial.outcome at hresp
  have hbits_ne : bits ≠ 0#u32 := fun e => by subst e; exact absurd hpos_bits (by decide)
  have hbv_eq : val.bv = BitVec.ofNat 64 (nonceAt r.bytes.val r.pos.val) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hval]
    exact (Nat.mod_eq_of_lt val.bv.isLt).symm
  by_cases hge : nonceAt r.bytes.val r.pos.val ≥ bound.val
  · have hge_u : val ≥ bound := by change val.val ≥ bound.val; omega
    have hne : nonceError val bound bits = some .NonceOutOfBounds := by
      simp [nonceError, hbits_ne, hge_u]
    rw [hne] at hresp
    obtain ⟨rfl, _, hkeys⟩ := hresp
    obtain ⟨msg, hmsg⟩ := channel_error_msg_eq .NonceOutOfBounds
    change (do
      let s ← channel_error_msg .NonceOutOfBounds
      ok ((core.result.Result.Err s : core.result.Result (alloc.vec.Vec F128) Str), r1, _)) ⦃ _ ⦄
    rw [hmsg, bind_ok]
    apply (WP.spec_ok _).mpr
    rw [ite_eq_left hge]
    refine ⟨hr1_b, hr1_p, ⟨msg, rfl⟩, ?_⟩
    simpa [FieldTrial.keys] using congrArg (Channel.log f ch.history) hkeys
  · have hnot_ge_u : ¬(val ≥ bound) := by change ¬(val.val ≥ bound.val); omega
    have hne : nonceError val bound bits = none := by
      simp [nonceError, hbits_ne, hnot_ge_u]
    rw [hne] at hresp
    dsimp only at hresp
    rw [hbv_eq] at hresp
    by_cases htag : (Verifier.Query.eight
        (stream f (Channel.block (Channel.prepare f s bits.val) bits.val
          (BitVec.ofNat 64 (nonceAt r.bytes.val r.pos.val))) m 0) 7).val < 2 ^ (64 - bits.val)
    · rw [ite_eq_left htag] at hresp
      simp only [ite_true] at hresp
      obtain ⟨v, rfl, hv_val, hst_after, hkeys⟩ := hresp
      change ok ((core.result.Result.Ok v : core.result.Result (alloc.vec.Vec F128) Str), r1, _) ⦃ _ ⦄
      apply (WP.spec_ok _).mpr
      rw [ite_eq_right hge, ite_eq_left htag]
      have hcw : FieldTrial.count (decide (bits > 0#u32)) count.val = m + 1 := by
        rw [hw_true]; exact hcount
      rw [hcw] at hkeys
      have hv_val' : v.val = List.ofFn (FieldTrial.output true
          (stream f (Channel.block (Channel.prepare f s bits.val) bits.val
            (BitVec.ofNat 64 (nonceAt r.bytes.val r.pos.val))) m) count hfit) := by
        refine hv_val.trans ?_
        suffices ∀ (w : Bool) (hw : w = true)
            (hf : count.val * 2 ≤ FieldStream.front w + m * 8),
            List.ofFn (FieldTrial.output w _ count hf) =
              List.ofFn (FieldTrial.output true _ count hfit) from
          this _ hw_true hfit'
        rintro _ rfl _
        rfl
      refine ⟨hr1_b, hr1_p, v, rfl, hv_val', ?_, hst_after.cv, ?_⟩
      · refine ⟨?_, rfl, Channel.consistent f hcons _⟩
        rw [Driver.cv, hst_after.cv]
        exact hst_after
      · dsimp only [FieldTrial.keys] at hkeys ⊢
        simp only [hkeys, Channel.log, List.foldl_append]
        rfl
    · rw [ite_eq_right htag] at hresp
      obtain ⟨rfl, _, hkeys⟩ := hresp
      obtain ⟨msg, hmsg⟩ := channel_error_msg_eq .InvalidPowNonce
      change (do
        let s ← channel_error_msg .InvalidPowNonce
        ok ((core.result.Result.Err s : core.result.Result (alloc.vec.Vec F128) Str), r1, _)) ⦃ _ ⦄
      rw [hmsg, bind_ok]
      apply (WP.spec_ok _).mpr
      rw [ite_eq_right hge, ite_eq_right htag]
      refine ⟨hr1_b, hr1_p, ⟨msg, rfl⟩, ?_⟩
      dsimp only [FieldTrial.keys] at hkeys ⊢
      simp only [hkeys, Channel.log, List.foldl_append]
      rfl

/-! ### `verify_batch`, `draw_mask_weights`, `verify_crossing`, and `Front.game` composition -/

private theorem plain_draw_eq (f : Channel.Table) (ch : Live)
    {s : Channel.State} (hstored : Stored s ch.channel) (hpend : ch.pending = s.calls)
    (hcons : Sampling.Consistent f ch.history)
    (k : Usize) (m : ℕ) (hsmall : m + 1 < 2 ^ 64) (hfit : k.val * 2 ≤ 4 + m * 8)
    (hcount : FieldTrial.count false k.val = m + 1) :
    (methods f).verify_and_sample_vec ch 0#u64 0#u32 k ⦃ res =>
      let b := Channel.block s 0 0
      let z := stream f b m
      ∃ v, res.1 = .Ok v ∧
        v.val = List.ofFn (FieldTrial.output false z k hfit) ∧
        Driver.Valid f res.2 ∧
        Driver.cv res.2 = (z 0).1 ∧
        res.2.history = recorded f (Channel.log f ch.history s.calls) b m ⦄ := by
  unfold methods Driver.many
  dsimp only
  rw [show unfiltered = ok () from rfl, bind_ok, hpend]
  have hfit' : k.val * 2 ≤ FieldStream.front (decide (0#u32 > 0#u32)) + m * 8 := hfit
  apply WP.spec_bind (FieldTrial.channel_eq f allFields () (fun _ => true) k
    (fun _ _ => rfl) hstored 0#u64 core.num.U64.MAX 0#u32 (by decide) m hsmall hfit')
  intro resp hresp
  apply (WP.spec_ok _).mpr
  let b0 := Channel.block s 0 0
  let z0 := stream f b0 m
  let w0 := decide (0#u32 > 0#u32)
  change (if (Verifier.Query.eight (z0 0) 7).val < 2 ^ (64 - 0) then
    if true = true then
      FieldTrial.accepted (z0 0).1 (List.ofFn (FieldTrial.output w0 z0 k hfit'))
        (s.calls ++ FieldTrial.queries b0 (FieldTrial.count w0 k.val)) resp
    else FieldTrial.rejected s (FieldTrial.queries b0 (FieldTrial.count w0 k.val)) .ChallengeRejected resp
    else FieldTrial.rejected s (FieldTrial.queries b0 1) .InvalidPowNonce resp) at hresp
  have htag : (Verifier.Query.eight (z0 0) 7).val < 2 ^ (64 - 0) :=
    (Verifier.Query.eight (z0 0) 7).isLt
  rw [ite_eq_left htag] at hresp
  simp only [↓reduceIte] at hresp
  obtain ⟨v, hok, hv_val, hst_after, hkeys⟩ := hresp
  have hw0 : w0 = false := rfl
  have hcw : FieldTrial.count w0 k.val = m + 1 := by rw [hw0]; exact hcount
  rw [hcw] at hkeys
  have hv_val' : v.val = List.ofFn (FieldTrial.output false z0 k hfit) := by
    refine hv_val.trans ?_
    suffices ∀ (w : Bool) (hw : w = false)
        (hf : k.val * 2 ≤ FieldStream.front w + m * 8),
        List.ofFn (FieldTrial.output w z0 k hf) =
          List.ofFn (FieldTrial.output false z0 k hfit) from
      this w0 hw0 hfit'
    rintro _ rfl _
    rfl
  refine ⟨v, hok, hv_val', ?_, hst_after.cv, ?_⟩
  · refine ⟨?_, rfl, Channel.consistent f hcons _⟩
    rw [Driver.finish, Driver.cv, hst_after.cv]
    exact hst_after
  · simp only [Driver.finish, hkeys, Channel.log, List.foldl_append]
    rfl

theorem verify_batch_eq (f : Channel.Table) (I : Composition.Circuit)
    (port_log : Usize) (hport : port_log.val ≤ 21)
    {ch : Live} (hvalid : Driver.Valid f ch)
    {chals : InnerChals} {t : InnerTape}
    (hrep : InnerReplay.Represents chals t (Driver.cv ch))
    {c : Composition.Pads} {cts : InnerCts} (hcts : MatchesCts c cts)
    (responses : Responses)
    (inp : Crossing.Input)
    (hcv : inp.cv = Driver.cv ch)
    (hplan : inp.plan = t.plan I c)
    (hx : inp.x = responses.x) (hy : inp.y = responses.y) :
    verify_batch (methods f) port_log chals cts responses ch ⦃ res =>
      if Crossing.u inp f = 0 then
        (∃ msg, res.1 = .Err msg) ∧ res.2.history = Crossing.first inp f ch.history
      else
        ∃ bat, res.1 = .Ok bat ∧
          ExpansionMatches port_log t inp.plan bat.base ∧
          bat.u = Crossing.u inp f ∧
          bat.responses = responses ∧
          bat.a = (Crossing.ad inp f).1 ∧
          bat.d = (Crossing.ad inp f).2 ∧
          Driver.Valid f res.2 ∧
          Driver.cv res.2 = Bridge.resume f (Crossing.j inp f) ∧
          res.2.history = Crossing.second inp f ch.history ⦄ := by
  unfold verify_batch
  apply WP.spec_bind (bridge_expand_eq I port_log hport hrep hcts)
  intro base hbase
  rw [← hplan] at hbase
  have hst0 : Stored (Channel.empty inp.cv) ch.channel := hcv ▸ hvalid.1
  have hpend0 : ch.pending = (Channel.empty inp.cv).calls := hvalid.2.1
  have hsample1 : (methods f).verify_and_sample ch 0#u64 0#u32 ⦃ r =>
      r.1 = .Ok (Crossing.u inp f) ∧
      Driver.Valid f r.2 ∧
      Driver.cv r.2 = Bridge.resume f (Crossing.start inp) ∧
      r.2.history = Crossing.first inp f ch.history ⦄ := by
    have hvec := plain_draw_eq f ch hst0 hpend0 hvalid.2.2 1#usize 0
      (by decide) (by decide) (by decide)
    unfold methods at hvec ⊢
    dsimp only at hvec ⊢
    rw [show unfiltered = ok () from rfl, bind_ok] at hvec ⊢
    apply WP.spec_bind hvec
    rintro ⟨ro, ch1⟩ ⟨v, rfl, hv_val, hval1, hcv1, hhist1⟩
    dsimp only at hval1 hcv1 hhist1
    have hb_start : Channel.block (Channel.empty inp.cv) 0 0 = Crossing.start inp := rfl
    rw [hb_start] at hv_val hcv1 hhist1
    have hv_u : v.val = [Crossing.u inp f] := by
      refine hv_val.trans ?_
      rw [List.ofFn_succ, List.ofFn_zero]
      rfl
    change pop (core.result.Result.Ok v) ch1 ⦃ _ ⦄
    rw [Driver.scalar hv_u]
    exact (WP.spec_ok _).mpr ⟨rfl, hval1, hcv1, hhist1⟩
  apply WP.spec_bind hsample1
  rintro ⟨ru, ch1⟩ ⟨rfl, hval1, hcv1, hhist1⟩
  dsimp only at hval1 hcv1 hhist1
  change (do
    let fz ← F128.ZERO
    let b ← F128.Insts.CoreCmpPartialEqF128.eq (Crossing.u inp f) fz
    if b = true then
      ok ((core.result.Result.Err (toStr "bridge: zero response challenge") : core.result.Result Batched Str), ch1)
    else do
      let s ← Std.lift (Array.make 2#usize [responses.x, responses.y]).to_slice
      let ch2 ← (methods f).observe_slice ch1 s
      let (r1, ch3) ← (methods f).verify_and_sample_vec ch2 0#u64 0#u32 2#usize
      match r1 with
      | core.result.Result.Ok m => do
        let f1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) m 0#usize
        let f2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) m 1#usize
        ok (core.result.Result.Ok ({ base := base, u := Crossing.u inp f, responses := responses, a := f1, d := f2 } : Batched), ch3)
      | core.result.Result.Err _ =>
        ok ((core.result.Result.Err (toStr "bridge: mixing coefficients") : core.result.Result Batched Str), ch3)) ⦃ _ ⦄
  rw [show F128.ZERO = ok (0 : F128) from rfl, bind_ok]
  by_cases hu0 : Crossing.u inp f = 0
  · have hcmp : F128.Insts.CoreCmpPartialEqF128.eq (Crossing.u inp f) 0 ⦃ b => b = true ⦄ := by
      rw [compare_eq]
      exact (WP.spec_ok _).mpr (decide_eq_true hu0)
    apply WP.spec_bind hcmp
    rintro _ rfl
    change ok ((core.result.Result.Err (toStr "bridge: zero response challenge") : core.result.Result Batched Str), ch1) ⦃ _ ⦄
    apply (WP.spec_ok _).mpr
    rw [ite_eq_left hu0]
    exact ⟨⟨_, rfl⟩, hhist1⟩
  · have hcmp : F128.Insts.CoreCmpPartialEqF128.eq (Crossing.u inp f) 0 ⦃ b => b = false ⦄ := by
      rw [compare_eq]
      exact (WP.spec_ok _).mpr (decide_eq_false hu0)
    apply WP.spec_bind hcmp
    rintro _ rfl
    change (do
      let s ← Std.lift (Array.make 2#usize [responses.x, responses.y]).to_slice
      let ch2 ← (methods f).observe_slice ch1 s
      let (r1, ch3) ← (methods f).verify_and_sample_vec ch2 0#u64 0#u32 2#usize
      match r1 with
      | core.result.Result.Ok m => do
        let f1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) m 0#usize
        let f2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) m 1#usize
        ok (core.result.Result.Ok ({ base := base, u := Crossing.u inp f, responses := responses, a := f1, d := f2 } : Batched), ch3)
      | core.result.Result.Err _ =>
        ok ((core.result.Result.Err (toStr "bridge: mixing coefficients") : core.result.Result Batched Str), ch3)) ⦃ _ ⦄
    step as ⟨s_xy, hs_xy⟩
    have hs_xy_val : s_xy.val = [inp.x, inp.y] := by
      rw [hs_xy, Array.val_to_slice, Array.make_val, hx, hy]
    have hobs_xy : (methods f).observe_slice ch1 s_xy ⦃ ch2 =>
        let sp : Channel.State := ⟨Bridge.resume f (Crossing.start inp), Entry.fields [inp.x, inp.y], []⟩
        Stored sp ch2.channel ∧ ch2.pending = [] ∧ ch2.history = ch1.history ⦄ := by
      unfold methods Driver.observe
      dsimp only
      rw [hval1.2.1]
      have hst1 : Stored (Channel.empty (Bridge.resume f (Crossing.start inp))) ch1.channel :=
        hcv1 ▸ hval1.1
      apply WP.spec_bind (Framing.fields_loop f hst1 s_xy)
      rintro ⟨c2, cs2⟩ ⟨hst2, hcs2⟩
      rw [hs_xy_val] at hst2 hcs2
      have hchunk : Channel.absorb f (Channel.empty (Bridge.resume f (Crossing.start inp)))
          (Entry.fields [inp.x, inp.y]) =
          ⟨Bridge.resume f (Crossing.start inp), Entry.fields [inp.x, inp.y], []⟩ := by
        rw [Channel.chunk _ _ _ (by simp [Channel.empty, fields_len])]
        rfl
      rw [hchunk] at hst2 hcs2
      exact (WP.spec_ok _).mpr ⟨hst2, hcs2, rfl⟩
    apply WP.spec_bind hobs_xy
    rintro ch2 ⟨hst2, hpend2, hhist2⟩
    have hcons2 : Sampling.Consistent f ch2.history := hhist2 ▸ hval1.2.2
    apply WP.spec_bind (plain_draw_eq f ch2 hst2 hpend2 hcons2 2#usize 0
      (by decide) (by decide) (by decide))
    rintro ⟨r_ad, ch3⟩ ⟨mVec, rfl, hm_val, hval3, hcv3, hhist3⟩
    dsimp only at hval3 hcv3 hhist3
    have hbj : Channel.block ⟨Bridge.resume f (Crossing.start inp), Entry.fields [inp.x, inp.y], []⟩ 0 0 =
        Crossing.j inp f := Prod.ext rfl (Bridge.pack_pair inp.x inp.y)
    rw [hbj] at hm_val hcv3 hhist3
    have hm_pair : mVec.val = [(Crossing.ad inp f).1, (Crossing.ad inp f).2] := by
      refine hm_val.trans ?_
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    have hm_len : mVec.val.length = 2 := by rw [hm_pair]; rfl
    change (do
      let f1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) mVec 0#usize
      let f2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) mVec 1#usize
      ok ((core.result.Result.Ok ({ base := base, u := Crossing.u inp f, responses := responses, a := f1, d := f2 } : Batched) :
        core.result.Result Batched Str), ch3)) ⦃ _ ⦄
    step as ⟨a_val, ha_val⟩
    step as ⟨d_val, hd_val⟩
    have ha_eq : a_val = (Crossing.ad inp f).1 := by
      have h1 : ([(Crossing.ad inp f).1, (Crossing.ad inp f).2] : List F128)[0]? = some a_val := by
        rw [← hm_pair, List.getElem?_eq_getElem (by omega), ha_val]
      exact Option.some.inj h1.symm
    have hd_eq : d_val = (Crossing.ad inp f).2 := by
      have h1 : ([(Crossing.ad inp f).1, (Crossing.ad inp f).2] : List F128)[1]? = some d_val := by
        rw [← hm_pair, List.getElem?_eq_getElem (by omega), hd_val]
      exact Option.some.inj h1.symm
    rw [ite_eq_right hu0]
    refine ⟨_, rfl, hbase, rfl, rfl, ha_eq, hd_eq, hval3, hcv3, ?_⟩
    rw [hhist3, hhist2, hhist1]
    rfl

theorem draw_mask_weights_eq (f : Channel.Table) (masks : MaskSchedule)
    (htotal : masks.total_masks = 3597#usize)
    {ch : Live} (hvalid : Driver.Valid f ch)
    (inp : Crossing.Input) {m0 : Speculation.RawLog}
    (hcv : Driver.cv ch = Bridge.resume f (Crossing.j inp f))
    (hhist : ch.history = Crossing.second inp f m0) :
    draw_mask_weights (methods f) masks ch ⦃ res =>
      ∃ wVec, res.1 = .Ok wVec ∧
        wVec.val = List.ofFn (Crossing.w inp f) ∧
        Driver.Valid f res.2 ∧
        Driver.cv res.2 = Bridge.resume f (Crossing.wKey inp f) ∧
        res.2.history = Crossing.third inp f m0 ⦄ := by
  unfold draw_mask_weights
  rw [htotal]
  have hst : Stored (Channel.empty (Bridge.resume f (Crossing.j inp f))) ch.channel :=
    hcv ▸ hvalid.1
  apply WP.spec_mono (plain_draw_eq f ch hst hvalid.2.1 hvalid.2.2 3597#usize 899
    (by decide) (by decide) (by decide))
  rintro ⟨ro, ch2⟩ ⟨wVec, hro, hw_val, hval2, hcv2, hhist2⟩
  have hbw : Channel.block (Channel.empty (Bridge.resume f (Crossing.j inp f))) 0 0 =
      Crossing.wKey inp f := rfl
  rw [hbw] at hw_val hcv2 hhist2
  refine ⟨wVec, hro, hw_val, hval2, hcv2, ?_⟩
  rw [hhist2, hhist]
  rfl

private theorem frame_mu_nonce {xs : List U8} {frame : Verifier.Recovery.Frame} {ws : List UInt64}
    (pass : Verifier.Recovery.parse ws (EntryCodec.proof xs) = some frame) :
    2004 ≤ xs.length ∧
    Fields.field xs 1986 = Verifier.Recovery.value frame.mu ∧
    nonceAt xs 2002 = frame.nonce.toNat ∧
    frame.nonce.toNat < 2 ^ 16 := by
  simp only [Verifier.Recovery.parse, _root_.Bind.bind, Option.bind_eq_some_iff] at pass
  obtain ⟨_, _, _, _, _, _, pass⟩ := pass
  split at pass
  · rename_i fit
    obtain rfl := Option.some.inj pass
    have hsz : 2004 ≤ (EntryCodec.proof xs).size := fit
    have hlen : 2004 ≤ xs.length := (EntryCodec.size xs) ▸ hsz
    have hmu : Fields.field xs 1986 =
        Verifier.Recovery.value (Verifier.Recovery.fieldAt (EntryCodec.proof xs) 1986 (by omega)) := by
      rw [EntryCodec.field_value]
      rfl
    have htwo : (xs.drop 2002).take 2 = [xs[2002]'(by omega), xs[2003]'(by omega)] := by
      apply List.ext_getElem
      · simp; omega
      · intro j _ hj
        simp only [List.length_cons, List.length_nil] at hj
        interval_cases j <;> simp
    have hlit : Verifier.Recovery.little (EntryCodec.proof xs) 2002 2 (by omega) = nonceAt xs 2002 := by
      rw [EntryCodec.number, htwo]
      simp [nonceAt, bytes, little, show 2002 < xs.length by omega,
        show 2003 < xs.length by omega]
    have hbound16 : nonceAt xs 2002 < 2 ^ 16 := by
      unfold nonceAt
      have h0 : (xs[2002]?.getD 0#u8).val < 256 := (xs[2002]?.getD 0#u8).bv.isLt
      have h1 : (xs[2002 + 1]?.getD 0#u8).val < 256 := (xs[2002 + 1]?.getD 0#u8).bv.isLt
      omega
    have hnonce : (UInt32.ofNat (Verifier.Recovery.little (EntryCodec.proof xs) 2002 2 fit)).toNat =
        nonceAt xs 2002 := by
      have hlit' : Verifier.Recovery.little (EntryCodec.proof xs) 2002 2 fit = nonceAt xs 2002 := hlit
      rw [hlit']
      change nonceAt xs 2002 % 4294967296 = nonceAt xs 2002
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨hlen, hmu, hnonce.symm, hnonce.symm ▸ hbound16⟩
  · contradiction

private theorem alpha_tag_iff (f : Channel.Table) (inp : Crossing.Input) :
    (Verifier.Query.eight (stream f (Crossing.trial inp f) 0 0) 7).val < 2 ^ (64 - 8) ↔
      (Crossing.result inp f).1 = 0 := by
  unfold Crossing.result
  have hd := Simulator.divide_zero (by decide : 8 ≤ 64)
    (Verifier.Query.eight (stream f (Crossing.trial inp f) 0 0) 7)
  exact hd.symm.trans (@Fin.ext_iff (2 ^ 8) _ 0).symm

theorem verify_crossing_eq (f : Channel.Table) (I : Composition.Circuit)
    (port_log : Usize) (hport : port_log.val ≤ 21)
    (masks : MaskSchedule) (htotal : masks.total_masks = 3597#usize)
    {π : Slice U8} {frame : Verifier.Recovery.Frame} {ws : List UInt64}
    (pass : Verifier.Recovery.parse ws (EntryCodec.proof π.val) = some frame)
    {ch : Live} (hvalid : Driver.Valid f ch)
    {chals : InnerChals} {t : InnerTape}
    (hrep : InnerReplay.Represents chals t (Driver.cv ch))
    {cts : InnerCts} (hcts : MatchesCts (Tagged.pads frame) cts)
    (responses : Responses)
    (hx : responses.x = Verifier.Recovery.value frame.x)
    (hy : responses.y = Verifier.Recovery.value frame.y)
    (reader : WireReader) (hr_bytes : reader.bytes = π) (hr_pos : reader.pos.val = 1986)
    (k : Crossing.Next) :
    let inp := Front.input frame I (Driver.cv ch) t
    verify_crossing (methods f) port_log masks chals cts responses reader ch ⦃ res =>
      match res.1 with
      | .Err _ =>
        (res.2.2.history, false) =
          Ironwood.Table.play f (Raw.program (Crossing.game inp k)) ch.history
      | .Ok vc =>
        let v := Crossing.v inp f
        let alpha := (Crossing.result inp f).2
        Crossing.u inp f ≠ 0 ∧
        (Crossing.result inp f).1 = 0 ∧
        alpha ≠ 0 ∧
        ExpansionMatches port_log t inp.plan vc.batch.base ∧
        vc.batch.u = v.response.u ∧
        vc.batch.responses.x = v.response.x ∧
        vc.batch.responses.y = v.response.y ∧
        vc.batch.a = v.a ∧
        vc.batch.d = v.d ∧
        vc.mask_weights.val = List.ofFn (Crossing.w inp f) ∧
        vc.mu = v.mu ∧
        vc.alpha = alpha ∧
        vc.target = Opening.target v.response.plan + v.response.x ^ 2 +
          v.a * v.response.x + v.d * v.response.y + v.mu * alpha ∧
        res.2.1.bytes = π ∧
        res.2.1.pos.val = 2004 ∧
        Driver.Valid f res.2.2 ∧
        Driver.cv res.2.2 = Bridge.resume f (Crossing.trial inp f) ∧
        Driver.play f (k (Driver.cv res.2.2) v alpha) res.2.2 =
          Ironwood.Table.play f (Raw.program (Crossing.game inp k)) ch.history ⦄ := by
  intro inp
  obtain ⟨hπ_len, hmu_field, hnonce_at, hnonce_lt⟩ := frame_mu_nonce pass
  have hplay_game := Crossing.play_eq inp f ch.history k hvalid.2.2
  unfold verify_crossing
  apply WP.spec_bind (verify_batch_eq f I port_log hport hvalid hrep hcts responses inp
    rfl rfl hx.symm hy.symm)
  rintro ⟨r_bat, ch1⟩ hbat
  dsimp only at hbat
  by_cases hu0 : Crossing.u inp f = 0
  · rw [ite_eq_left hu0] at hbat
    obtain ⟨⟨msg, rfl⟩, hhist1⟩ := hbat
    have hbr : core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Err msg : core.result.Result Batched Str) ⦃ cf =>
        cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err msg) ⦄ :=
      (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hbr
    rintro _ rfl
    have hfr : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        VerifiedCrossing (core.convert.FromSame Str) (core.result.Result.Err msg) ⦃ r4 =>
        r4 = core.result.Result.Err msg ⦄ := by
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok]
    apply WP.spec_bind hfr
    rintro _ rfl
    apply (WP.spec_ok _).mpr
    dsimp only
    rw [hplay_game, Crossing.play, ite_eq_left hu0, hhist1]
  · rw [ite_eq_right hu0] at hbat
    obtain ⟨bat, rfl, hbase, hbat_u, hbat_resp, hbat_a, hbat_d, hval1, hcv1, hhist1⟩ := hbat
    have hbr : core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok bat : core.result.Result Batched Str) ⦃ cf =>
        cf = core.ops.control_flow.ControlFlow.Continue bat ⦄ :=
      (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hbr
    rintro _ rfl
    apply WP.spec_bind (draw_mask_weights_eq f masks htotal hval1 inp hcv1 hhist1)
    rintro ⟨r_w, ch2⟩ ⟨wVec, rfl, hw_val, hval2, hcv2, hhist2⟩
    dsimp only at hval2 hcv2 hhist2
    have hr_pos_le : reader.pos.val ≤ reader.bytes.val.length := by
      rw [hr_bytes, hr_pos]; omega
    have hst2 : Stored (Channel.empty (Bridge.resume f (Crossing.wKey inp f))) ch2.channel :=
      hcv2 ▸ hval2.1
    apply WP.spec_bind (read_and_observe_field_eq f reader ch2 hr_pos_le hst2 hval2.2.1)
    rintro ⟨r_mu, reader1, ch3⟩ hmu_res
    dsimp only at hmu_res
    have hfit_mu : reader.pos.val + 16 ≤ reader.bytes.val.length := by
      rw [hr_bytes, hr_pos]; omega
    rw [ite_eq_left hfit_mu] at hmu_res
    obtain ⟨hr_mu, hr1_b, hr1_p, hst3, hpend3, hhist3⟩ := hmu_res
    have hmu_eq : Fields.field reader.bytes.val reader.pos.val = inp.mu := by
      rw [hr_bytes, hr_pos, hmu_field]
      rfl
    rw [hmu_eq] at hr_mu hst3 hpend3
    subst hr_mu
    have hchunk_mu : Channel.absorb f (Channel.empty (Bridge.resume f (Crossing.wKey inp f)))
        (Entry.fields [inp.mu]) =
        ⟨Bridge.resume f (Crossing.wKey inp f), Entry.fields [inp.mu], []⟩ := by
      rw [Channel.chunk _ _ _ (by simp [Channel.empty, fields_len])]
      rfl
    rw [hchunk_mu] at hst3 hpend3
    change (do
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok inp.mu : core.result.Result F128 Str)
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 => do
        let i ← 1#u64 <<< 16#i32
        let (r3, reader2, ch4) ← read_and_draw_bounded (methods f) reader1 ch3 MASK_BITS 1#usize 2#usize i
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue alpha_vec => do
          let alpha ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) alpha_vec 0#usize
          let fz ← F128.ZERO
          let b ← F128.Insts.CoreCmpPartialEqF128.eq alpha fz
          if b = true then
            ok ((core.result.Result.Err (toStr "zero mask coefficient") : core.result.Result VerifiedCrossing Str), reader2, ch4)
          else do
            let f1 ← Batched.target bat
            let f2 ← F128.mul val1 alpha
            let target ← F128.xor f1 f2
            ok ((core.result.Result.Ok ({ batch := bat, mask_weights := wVec, mu := val1, alpha := alpha, target := target } : VerifiedCrossing) :
              core.result.Result VerifiedCrossing Str), reader2, ch4)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            VerifiedCrossing (core.convert.FromSame Str) residual
          ok (r4, reader2, ch4)
      | core.ops.control_flow.ControlFlow.Break _ => _) ⦃ _ ⦄
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨boundU, hboundU⟩
    have hbound_val : boundU.val = 2 ^ 16 := by scalar_tac
    have hr1_bytes : reader1.bytes = π := hr1_b.trans hr_bytes
    have hr1_pos : reader1.pos.val = 2002 := by rw [hr1_p, hr_pos]
    have hfit_n : reader1.pos.val + 2 ≤ reader1.bytes.val.length := by
      rw [hr1_bytes, hr1_pos]; omega
    have hcons3 : Sampling.Consistent f ch3.history := hhist3 ▸ hval2.2.2
    have hmask_bits_pos : MASK_BITS > 0#u32 := by unfold MASK_BITS; decide
    have hmask_bits_le : MASK_BITS.val ≤ 64 := by unfold MASK_BITS; decide
    apply WP.spec_bind (read_and_draw_bounded_two_eq f reader1 ch3 hfit_n hst3 hpend3 hcons3
      MASK_BITS hmask_bits_pos hmask_bits_le 1#usize boundU 0 (by decide) (by decide) (by decide))
    rintro ⟨r_al, reader2, ch4⟩ ⟨hr2_b, hr2_p, hal_res⟩
    dsimp only at hr2_b hr2_p hal_res
    have hnv_eq : nonceAt reader1.bytes.val reader1.pos.val = inp.i.toNat := by
      rw [hr1_bytes, hr1_pos, hnonce_at]
      rfl
    have hnot_ge : ¬(nonceAt reader1.bytes.val reader1.pos.val ≥ boundU.val) := by
      rw [hnv_eq, hbound_val]
      exact not_le.mpr hnonce_lt
    have hnot_ge_inp : ¬(inp.i.toNat ≥ 2 ^ 16) := not_le.mpr hnonce_lt
    rw [ite_eq_right hnot_ge] at hal_res
    have hprep_mu : Channel.prepare f ⟨Bridge.resume f (Crossing.wKey inp f), Entry.fields [inp.mu], []⟩
        MASK_BITS.val = ⟨Bridge.resume f (Crossing.wKey inp f), Entry.fields [inp.mu], []⟩ := by
      unfold Channel.prepare
      rw [ite_eq_right]
      rintro ⟨_, hgt⟩
      simp [fields_len] at hgt
    have hbv_i : BitVec.ofNat 64 (nonceAt reader1.bytes.val reader1.pos.val) =
        inp.i.toBitVec.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide), hnv_eq]
      exact Nat.mod_eq_of_lt (lt_trans hnonce_lt (by decide))
    have hm_bits_val : MASK_BITS.val = 8 := by unfold MASK_BITS; rfl
    have hbtrial : Channel.block
        (Channel.prepare f ⟨Bridge.resume f (Crossing.wKey inp f), Entry.fields [inp.mu], []⟩ MASK_BITS.val)
        MASK_BITS.val (BitVec.ofNat 64 (nonceAt reader1.bytes.val reader1.pos.val)) =
        Crossing.trial inp f := by
      rw [hprep_mu, hbv_i, hm_bits_val]
      exact Prod.ext rfl (Bridge.tag_one inp.mu (inp.i.toBitVec.setWidth 64))
    rw [hbtrial] at hal_res
    have hlog3 : Channel.log f ch3.history
        (Channel.prepare f ⟨Bridge.resume f (Crossing.wKey inp f), Entry.fields [inp.mu], []⟩ MASK_BITS.val).calls =
        Crossing.third inp f ch.history := by
      rw [hprep_mu]
      exact hhist3.trans hhist2
    rw [hlog3] at hal_res
    by_cases htag : (Verifier.Query.eight (stream f (Crossing.trial inp f) 0 0) 7).val <
        2 ^ (64 - MASK_BITS.val)
    · rw [ite_eq_left htag] at hal_res
      rw [hm_bits_val] at htag
      have htag0 : (Crossing.result inp f).1 = 0 := (alpha_tag_iff f inp).mp htag
      obtain ⟨alVec, rfl, hal_val, hval4, hcv4, hhist4⟩ := hal_res
      have hal_single : alVec.val = [(Crossing.result inp f).2] := by
        refine hal_val.trans ?_
        rw [List.ofFn_succ, List.ofFn_zero]
        rfl
      have hal_len : alVec.val.length = 1 := by rw [hal_single]; rfl
      change (do
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok alVec : core.result.Result (alloc.vec.Vec F128) Str)
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue alpha_vec => do
          let alpha ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128) alpha_vec 0#usize
          let fz ← F128.ZERO
          let b ← F128.Insts.CoreCmpPartialEqF128.eq alpha fz
          if b = true then
            ok ((core.result.Result.Err (toStr "zero mask coefficient") : core.result.Result VerifiedCrossing Str), reader2, ch4)
          else do
            let f1 ← Batched.target bat
            let f2 ← F128.mul inp.mu alpha
            let target ← F128.xor f1 f2
            ok ((core.result.Result.Ok ({ batch := bat, mask_weights := wVec, mu := inp.mu, alpha := alpha, target := target } : VerifiedCrossing) :
              core.result.Result VerifiedCrossing Str), reader2, ch4)
        | core.ops.control_flow.ControlFlow.Break _ => _) ⦃ _ ⦄
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec alVec 0#usize (by
        change 0 < alVec.val.length; omega))
      intro alpha halpha
      have halpha_eq : alpha = (Crossing.result inp f).2 := by
        have h1 : ([(Crossing.result inp f).2] : List F128)[0]? = some alpha := by
          rw [← hal_single, List.getElem?_eq_getElem (by omega), halpha]
          rfl
        exact Option.some.inj h1.symm
      rw [show F128.ZERO = ok (0 : F128) from rfl, bind_ok]
      by_cases hal0 : alpha = 0
      · have hcmp : F128.Insts.CoreCmpPartialEqF128.eq alpha 0 ⦃ b => b = true ⦄ := by
          rw [compare_eq]
          exact (WP.spec_ok _).mpr (decide_eq_true hal0)
        apply WP.spec_bind hcmp
        rintro _ rfl
        change ok ((core.result.Result.Err (toStr "zero mask coefficient") : core.result.Result VerifiedCrossing Str), reader2, ch4) ⦃ _ ⦄
        apply (WP.spec_ok _).mpr
        dsimp only
        have hfail : ¬((Crossing.result inp f).1 = 0 ∧ (Crossing.result inp f).2 ≠ 0) := by
          rw [← halpha_eq, hal0]
          exact fun h => h.2 rfl
        rw [hplay_game, Crossing.play, ite_eq_right hu0, ite_eq_right hnot_ge_inp,
          ite_eq_right hfail, hhist4]
        rfl
      · have hcmp : F128.Insts.CoreCmpPartialEqF128.eq alpha 0 ⦃ b => b = false ⦄ := by
          rw [compare_eq]
          exact (WP.spec_ok _).mpr (decide_eq_false hal0)
        apply WP.spec_bind hcmp
        rintro _ rfl
        change (do
          let f1 ← Batched.target bat
          let f2 ← F128.mul inp.mu alpha
          let target ← F128.xor f1 f2
          ok ((core.result.Result.Ok ({ batch := bat, mask_weights := wVec, mu := inp.mu, alpha := alpha, target := target } : VerifiedCrossing) :
            core.result.Result VerifiedCrossing Str), reader2, ch4)) ⦃ _ ⦄
        apply WP.spec_bind (batched_target_eq bat)
        intro bt hbt
        apply WP.spec_bind (tower_mul inp.mu alpha)
        intro mual hmual
        rw [xor_eq, bind_ok]
        apply (WP.spec_ok _).mpr
        dsimp only
        have hpass : (Crossing.result inp f).1 = 0 ∧ (Crossing.result inp f).2 ≠ 0 :=
          ⟨htag0, halpha_eq ▸ hal0⟩
        refine ⟨hu0, htag0, halpha_eq ▸ hal0, hbase, hbat_u, ?_, ?_, hbat_a, hbat_d,
          hw_val, rfl, halpha_eq, ?_, hr2_b.trans hr1_bytes, ?_, hval4, hcv4, ?_⟩
        · rw [hbat_resp, hx]; rfl
        · rw [hbat_resp, hy]; rfl
        · rw [hbt, hmual, hbase.target, hbat_resp, hx, hy, hbat_a, hbat_d, halpha_eq]
          rfl
        · rw [hr2_p, hr1_pos]
        · rw [hplay_game, Crossing.play, ite_eq_right hu0, ite_eq_right hnot_ge_inp,
            ite_eq_left hpass, Driver.play, hcv4, hhist4]
          rfl

    · rw [ite_eq_right htag] at hal_res
      rw [hm_bits_val] at htag
      have htag_ne : (Crossing.result inp f).1 ≠ 0 := mt (alpha_tag_iff f inp).mpr htag
      obtain ⟨⟨msg, rfl⟩, hhist4⟩ := hal_res
      have hbr3 : core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Err msg : core.result.Result (alloc.vec.Vec F128) Str) ⦃ cf =>
          cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err msg) ⦄ :=
        (WP.spec_ok _).mpr rfl
      apply WP.spec_bind hbr3
      rintro _ rfl
      have hfr3 : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          VerifiedCrossing (core.convert.FromSame Str) (core.result.Result.Err msg) ⦃ r4 =>
          r4 = core.result.Result.Err msg ⦄ := by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok]
      apply WP.spec_bind hfr3
      rintro _ rfl
      apply (WP.spec_ok _).mpr
      dsimp only
      have hfail : ¬((Crossing.result inp f).1 = 0 ∧ (Crossing.result inp f).2 ≠ 0) :=
        fun h => htag_ne h.1
      rw [hplay_game, Crossing.play, ite_eq_right hu0, ite_eq_right hnot_ge_inp,
        ite_eq_right hfail, hhist4]
      rfl

/-- Execute the complete RSM2 prefix + inner transcript + bridge crossing
from 200 public statement bytes and raw proof bytes up to `TAIL_START` (`pos = 2004`). -/
def runFrontCrossing (f : Channel.Table) (port_log : Usize) (masks : MaskSchedule)
    (seed : Aeneas.Std.Array U8 32#usize) (b : Statement.Input) (π : Slice U8)
    (dst : Slice F128) (l : Speculation.RawLog) :
    Result (Option (Entry.Pins × VerifiedCrossing × WireReader × InnerChals) ×
      Speculation.RawLog × Option Live) := do
  let w ← recovery.public_words b
  let (start, prior) ← composition.recovery.begin (compress f)
    seed 26#usize w.to_slice π 21#usize []
  match start with
  | .Err _ => ok (none, Channel.log f l prior, none)
  | .Ok (io, inner, responses) =>
    match io.wire with
    | .Write _ => ok (none, Channel.log f l prior, none)
    | .Read r =>
      let o ← EntryCodec.read r inner responses dst
      match o with
      | none => ok (none, Channel.log f l prior, none)
      | some m =>
        let msgRes ← InnerReplay.runMessage f io.channel prior m l
        match msgRes.1, msgRes.2.2 with
        | some (pins, resp, rest, chals), some after =>
          let (vcRes, rest2, after2) ←
            verify_crossing (methods f) port_log masks chals m.inner.cts resp rest after
          match vcRes with
          | .Err _ => ok (none, after2.history, some after2)
          | .Ok vc => ok (some (pins, vc, rest2, chals), after2.history, some after2)
        | _, _ => ok (none, msgRes.2.1, msgRes.2.2)

/-- Complete end-to-end correspondence of `runFrontCrossing` with the RSM2
`Front.game` for any post-bridge continuation `k` (`Tail.invoke`). -/
theorem front_crossing_eq {C : R1CS.ChipCircuit} (dims : Dimensions C)
    (f : Channel.Table) {l : Speculation.RawLog} (valid : Sampling.Consistent f l)
    (port_log : Usize) (hport : port_log.val ≤ 21)
    (masks : MaskSchedule) (htotal : masks.total_masks = 3597#usize)
    (seed : Aeneas.Std.Array U8 32#usize) (b : Statement.Input) (π : Slice U8)
    (dst : Slice F128) (len : dst.val.length = 2)
    (k : Verifier.Recovery.Frame → Front.End) :
    let x := Statement.bytes b
    let d := Channel.seed (bytes seed.val)
    let rawGame : Game Bool :=
      match Verifier.Recovery.parse (Entry.words x) (EntryCodec.proof π.val) with
      | none => .done false
      | some a => Front.game d x a (binary dims x) (k a)
    runFrontCrossing f port_log masks seed b π dst l ⦃ res =>
      Verifier.Recovery.PublicPrefix (binary dims x) (Entry.words x) ∧
      match res.1 with
      | none => (res.2.1, false) = Ironwood.Table.play f (Raw.program rawGame) l
      | some (pins, vc, rest2, chals) =>
        ∃ a after1 after2, ∃ hoff : offGrid chals.z_skip,
          let t := InnerReplay.tapeOf chals hoff (Driver.cv after1)
          let inp := Front.input a (binary dims x) (Driver.cv after1) t
          let v := Crossing.v inp f
          let alpha := (Crossing.result inp f).2
          Verifier.Recovery.parse (Entry.words x) (EntryCodec.proof π.val) = some a ∧
          res.2 = (after2.history, some after2) ∧
          Driver.Valid f after2 ∧
          Driver.cv after2 = Bridge.resume f (Crossing.trial inp f) ∧
          Crossing.u inp f ≠ 0 ∧
          (Crossing.result inp f).1 = 0 ∧
          alpha ≠ 0 ∧
          ExpansionMatches port_log t inp.plan vc.batch.base ∧
          vc.batch.u = v.response.u ∧
          vc.batch.responses.x = v.response.x ∧
          vc.batch.responses.y = v.response.y ∧
          vc.batch.a = v.a ∧
          vc.batch.d = v.d ∧
          vc.mask_weights.val = List.ofFn (Crossing.w inp f) ∧
          vc.mu = v.mu ∧
          vc.alpha = alpha ∧
          vc.target = Opening.target v.response.plan + v.response.x ^ 2 +
            v.a * v.response.x + v.d * v.response.y + v.mu * alpha ∧
          rest2.bytes = π ∧
          rest2.pos.val = 2004 ∧
          Driver.play f (k a pins t (Driver.cv after2) v alpha) after2 =
            Ironwood.Table.play f (Raw.program rawGame) l ⦄ := by
  intro x d rawGame
  unfold runFrontCrossing
  apply WP.spec_bind (EntryCodec.statement dims b)
  intro w hw
  apply WP.spec_bind (EntryCodec.begin_eq f seed w x hw.2 π)
  intro z started
  have pub : Verifier.Recovery.PublicPrefix (binary dims x) (Entry.words x) := hw.2 ▸ hw.1
  unfold EntryCodec.Initializes at started
  cases pass : Verifier.Recovery.parse (Entry.words x) (EntryCodec.proof π.val) with
  | none =>
    rw [pass] at started
    obtain ⟨_, rfl⟩ := started
    apply (WP.spec_ok _).mpr
    refine ⟨pub, ?_⟩
    simp [rawGame, pass, Channel.log]
    rfl
  | some a =>
    rw [pass] at started
    obtain ⟨c, r, inner, v, rfl, hc, readOK, src, off⟩ := started
    apply WP.spec_bind (EntryCodec.read_eq π dst len pass r readOK src off)
    rintro _ ⟨m, rfl, henc, hmatch, hbytes, hpos⟩
    let next : Entry.Pins → Tagged.Resume := fun pins out t =>
      Crossing.game (Front.input a (binary dims x) out t) (k a pins t)
    have hplay_raw : Ironwood.Table.play f (Raw.program (Front.game d x a (binary dims x) (k a))) l =
        Ironwood.Table.play f (Raw.program rawGame) l := by
      dsimp only [rawGame]
      rw [pass]
    apply WP.spec_bind (InnerReplay.runMessage_eq f valid henc hmatch x hc next)
    intro msgRes hmsg
    cases hres1 : msgRes.1 with
    | none =>
      rw [hres1] at hmsg
      cases hres22 : msgRes.2.2 <;> (
        apply (WP.spec_ok _).mpr
        exact ⟨pub, hmsg.trans hplay_raw⟩)
    | some quad =>
      rcases quad with ⟨pins, resp, rest, chals⟩
      rw [hres1] at hmsg
      obtain ⟨after1, hoff, hpair2, vafter1, hresp_eq, hrest_eq, hrep, hplay1⟩ := hmsg
      have hsecond : msgRes.2.2 = some after1 := congrArg Prod.snd hpair2
      rw [hsecond]
      have hcts : MatchesCts (Tagged.pads a) m.inner.cts := matches_cts_of_frame hmatch
      have hx_resp : resp.x = Verifier.Recovery.value a.x := hresp_eq ▸ hmatch.x
      have hy_resp : resp.y = Verifier.Recovery.value a.y := hresp_eq ▸ hmatch.y
      have hr_b : rest.bytes = π := hrest_eq ▸ hbytes
      have hr_p : rest.pos.val = 1986 := hrest_eq ▸ hpos
      let t := InnerReplay.tapeOf chals hoff (Driver.cv after1)
      apply WP.spec_bind (verify_crossing_eq f (binary dims x) port_log hport masks htotal
        pass vafter1 hrep hcts resp hx_resp hy_resp rest hr_b hr_p (k a pins t))
      rintro ⟨vcRes, rest2, after2⟩ hvc
      dsimp only at hvc
      cases vcRes with
      | Err _ =>
        apply (WP.spec_ok _).mpr
        exact ⟨pub, hvc.trans (hplay1.trans hplay_raw)⟩
      | Ok vc =>
        obtain ⟨hu_nz, htag0, hal_nz, hbase, hbu, hbx, hby, hba, hbd,
          hmw, hmu, hal, hbt, hr2_b, hr2_p, vafter2, hcv2, hplay2⟩ := hvc
        apply (WP.spec_ok _).mpr
        exact ⟨pub, a, after1, after2, hoff, rfl, rfl, vafter2, hcv2, hu_nz, htag0, hal_nz,
          hbase, hbu, hbx, hby, hba, hbd, hmw, hmu, hal, hbt, hr2_b, hr2_p,
          hplay2.trans (hplay1.trans hplay_raw)⟩

end Ironwood.Verifier.Rust.Bridge
