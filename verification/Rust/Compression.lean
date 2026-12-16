import Rust.Absorption
import Spec.Blake3

/-! Connect the extracted pure Rust BLAKE3 compression and XOF routines,
together with the tree-hashing external wrappers, to `HashBased.BLAKE3`
and the raw oracle `Channel.Table` interface. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Compression
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.compression
open HashBased
open Ironwood.Verifier.Query
open Ironwood.Verifier.Rust.Positions Ironwood.Verifier.Rust.Framing
set_option maxHeartbeats 1200000

private theorem array_ext {α : Type} {n : Usize} (a b : Aeneas.Std.Array α n)
    (h : a.val = b.val) : a = b := by
  rcases a with ⟨la⟩
  rcases b with ⟨lb⟩
  have heq := Data.ListN.ListN.toList_inj la lb h
  subst heq
  rfl

/-! ### 1. Equivalence of `B3` (`FunsExternal.lean`) and `HashBased.BLAKE3` (`Spec/Blake3.lean`) -/

private def toHalfStep (op : B3.HalfStep) : BLAKE3.HalfStep := ⟨op.k, op.m, op.rd, op.rb⟩

private theorem b3_advance (s : BLAKE3.State) (op : B3.HalfStep) :
    B3.advance s op = BLAKE3.advance s (toHalfStep op) := by
  cases op; rfl

private theorem b3_roundOps (m : BLAKE3.State) :
    (B3.roundOps m).map toHalfStep = BLAKE3.roundOps m := rfl

private theorem b3_schedule (n : Nat) (m : BLAKE3.State) :
    (B3.schedule n m).map toHalfStep = BLAKE3.schedule n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [B3.schedule, BLAKE3.schedule, List.map_append, b3_roundOps]
    congr 1
    exact ih _

private theorem b3_fold_next (ops : List B3.HalfStep) (v : Vector BLAKE3.Word 16) :
    ops.foldl B3.next v = (ops.map toHalfStep).foldl BLAKE3.next v := by
  induction ops generalizing v with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hnext : B3.next v op = BLAKE3.next v (toHalfStep op) := by
      simp only [B3.next, BLAKE3.next, b3_advance]
    rw [hnext]
    exact ih _

private theorem b3_readWord_eq : B3.readWord = BLAKE3.readWord := rfl
private theorem b3_iv_eq : B3.iv = BLAKE3.iv := rfl

theorem b3_compressValue_eq : B3.compressValue = BLAKE3.compressValue := by
  funext cv message counter length flags
  simp only [B3.compressValue, BLAKE3.compressValue, b3_fold_next, b3_schedule]
  rfl

theorem b3_chunk_eq : B3.chunk = BLAKE3.chunk := by
  funext key mode chunkIndex data root
  unfold B3.chunk BLAKE3.chunk
  rw [b3_compressValue_eq, b3_readWord_eq]

theorem b3_hashValue_eq : B3.hashValue = BLAKE3.hashValue := by
  funext key mode data
  unfold B3.hashValue BLAKE3.hashValue
  rw [b3_chunk_eq, b3_compressValue_eq]

theorem hash_bytes_eq (data : Slice U8) :
    compression.hash_bytes data ⦃ d =>
      d = digestToArray (BLAKE3.hashValue BLAKE3.iv 0 (sliceToBytes data)) ⦄ := by
  unfold compression.hash_bytes
  rw [b3_hashValue_eq, b3_iv_eq]
  simp only [spec_ok]

theorem derive_key_concat_eq (context : Str) (pref data : Slice U8) :
    compression.derive_key_concat context pref data ⦃ d =>
      let ctxDigest := BLAKE3.hashValue BLAKE3.iv 32 (sliceToBytes context)
      let ctxKey := Vector.ofFn fun i : Fin 8 => BLAKE3.readWord ctxDigest.toArray (4 * i.val)
      d = digestToArray (BLAKE3.hashValue ctxKey 64 (sliceToBytes pref ++ sliceToBytes data)) ⦄ := by
  unfold compression.derive_key_concat
  rw [b3_hashValue_eq, b3_iv_eq, b3_readWord_eq]
  simp only [spec_ok]

theorem bytes_digestToArray (d : Vector UInt8 32) :
    Framing.bytes (digestToArray d).val = d.toList.map UInt8.toBitVec := by
  simp [Framing.bytes, digestToArray, List.map_map]

/-! ### 2. Extracted Pure BLAKE3 Compression (`compress_cv` and `compress_xof`) -/

def stateOf (s : Buffer) : BLAKE3.State :=
  fun i => (s.val[i.val]'(by have := i.isLt; scalar_tac)).bv

def cvOf (cv : CV) : Fin 8 → BLAKE3.Word :=
  fun i => (cv.val[i.val]'(by have := i.isLt; scalar_tac)).bv

def permIter : ℕ → Fin 16 → Fin 16
  | 0, j => j
  | r + 1, j => permIter r (BLAKE3.perm.get j)

private theorem permIter_comm (r : ℕ) (j : Fin 16) :
    BLAKE3.perm.get (permIter r j) = permIter r (BLAKE3.perm.get j) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    simp only [permIter]
    exact ih (BLAKE3.perm.get j)

def msgAt (m : BLAKE3.State) : ℕ → BLAKE3.State
  | 0 => m
  | r + 1 => msgAt (fun i => m (BLAKE3.perm.get i)) r

private theorem msgAt_eq (m : BLAKE3.State) (r : ℕ) (j : Fin 16) :
    msgAt m r j = m (permIter r j) := by
  induction r generalizing m j with
  | zero => rfl
  | succ r ih =>
    simp only [msgAt, permIter]
    rw [ih (fun i => m (BLAKE3.perm.get i)) j, permIter_comm]

private theorem schedule_split (n : ℕ) (m : BLAKE3.State) :
    BLAKE3.schedule n m = ((List.range n).map fun r => BLAKE3.roundOps (msgAt m r)).flatten := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [BLAKE3.schedule, ih (fun i => m (BLAKE3.perm.get i)), List.range_succ_eq_map]
    simp [List.map_cons, List.flatten_cons, List.map_map, Function.comp_def, msgAt]

private theorem msg_perm_at (j : Fin 16) :
    (compression.MSG_PERMUTATION.val[j.val]'(by
      unfold compression.MSG_PERMUTATION; simp)).val = (BLAKE3.perm.get j).val := by
  unfold compression.MSG_PERMUTATION
  fin_cases j <;> rfl

private def RowMatch (sched : Aeneas.Std.Array (Aeneas.Std.Array Usize 16#usize) 7#usize)
    (r : ℕ) (limit : ℕ) : Prop :=
  ∀ k : Fin 16, k.val < limit →
    (sched.val[r]?.bind fun row => (row.val[k.val]?).map UScalar.val) =
      some (permIter r k).val

private theorem rowMatch_get (sched : Aeneas.Std.Array (Aeneas.Std.Array Usize 16#usize) 7#usize)
    {r : ℕ} (hr : r < 7) (h : RowMatch sched r 16) (k : Fin 16) :
    (((sched.val[r]'(by scalar_tac)).val)[k.val]'(by scalar_tac)).val = (permIter r k).val := by
  have hk := h k k.isLt
  rw [List.getElem?_eq_getElem (by scalar_tac), Option.bind_some,
    List.getElem?_eq_getElem (by scalar_tac), Option.map_some, Option.some.injEq] at hk
  exact hk

private theorem msg_schedule_loop0_spec
    (sched0 : Aeneas.Std.Array (Aeneas.Std.Array Usize 16#usize) 7#usize) :
    compression.MSG_SCHEDULE_loop0 sched0 0#usize ⦃ sched => RowMatch sched 0 16 ⦄ := by
  unfold compression.MSG_SCHEDULE_loop0
  apply loop.spec_decr_nat (fun p => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧ RowMatch p.1 0 p.2.val)
  · rintro ⟨sched, i⟩ ⟨hle, hrow⟩
    dsimp only at hle hrow
    simp only [compression.MSG_SCHEDULE_loop0.body]
    split
    · have hi : i.val < 16 := by scalar_tac
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [i1_post] at hk
      have hz : (0#usize).val = 0 := rfl
      simp only [index_mut_back_post, Array.set_val_eq, hz,
        List.getElem?_set_self (by scalar_tac : 0 < sched.val.length), Option.bind_some, a1_post]
      by_cases hki : k.val = i.val
      · rw [← hki, List.getElem?_set_self (by scalar_tac)]
        simp [permIter, hki]
      · have hne : i.val ≠ k.val := fun e => hki e.symm
        rw [List.getElem?_set_ne hne]
        have hp := hrow k (by omega)
        rw [List.getElem?_eq_getElem (by scalar_tac : 0 < sched.val.length),
          Option.bind_some] at hp
        simpa [a_post] using hp
    · have heq : i.val = 16 := by scalar_tac
      simp only [spec_ok]
      exact heq ▸ hrow
  · refine ⟨by simp, fun k hk => by simp at hk⟩

private theorem msg_schedule_loop1_loop0_spec
    (sched0 : Aeneas.Std.Array (Aeneas.Std.Array Usize 16#usize) 7#usize) (r : Usize)
    (hr_pos : 1 ≤ r.val) (hr_lt : r.val < 7)
    (hprev : ∀ r' < r.val, RowMatch sched0 r' 16) :
    compression.MSG_SCHEDULE_loop1_loop0 sched0 r 0#usize ⦃ sched =>
      ∀ r' < r.val + 1, RowMatch sched r' 16 ⦄ := by
  unfold compression.MSG_SCHEDULE_loop1_loop0
  apply loop.spec_decr_nat (fun p => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧ (∀ r' < r.val, RowMatch p.1 r' 16) ∧ RowMatch p.1 r.val p.2.val)
  · rintro ⟨sched, j⟩ ⟨hj_le, hold, hcur⟩
    dsimp only at hj_le hold hcur
    simp only [compression.MSG_SCHEDULE_loop1_loop0.body]
    split
    · have hj : j.val < 16 := by scalar_tac
      have hperm_len : compression.MSG_PERMUTATION.val.length = 16 :=
        compression.MSG_PERMUTATION.property
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hi1_eq : i1.val = (BLAKE3.perm.get ⟨j.val, hj⟩).val := by
        rw [hi1]; exact msg_perm_at ⟨j.val, hj⟩
      have hi1_lt : i1.val < 16 := by rw [hi1_eq]; exact (BLAKE3.perm.get _).isLt
      step as ⟨a, ha⟩
      step as ⟨i2, hi2⟩
      step*
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro r' hr' k hk
        have hne_r : r.val ≠ r' := by omega
        simp only [index_mut_back_post, Array.set_val_eq, List.getElem?_set_ne hne_r]
        exact hold r' hr' k hk
      · intro k hk
        rw [j1_post] at hk
        simp only [index_mut_back_post, Array.set_val_eq,
          List.getElem?_set_self (by scalar_tac : r.val < sched.val.length),
          Option.bind_some, a2_post]
        by_cases hkj : k.val = j.val
        · rw [← hkj, List.getElem?_set_self (by scalar_tac), Option.map_some, Option.some.injEq]
          rw [hi2]
          have hp := rowMatch_get sched (by omega : r.val - 1 < 7)
            (hold (r.val - 1) (by omega)) ⟨i1.val, hi1_lt⟩
          have hcat : r.val = (r.val - 1) + 1 := by omega
          conv_rhs => rw [hcat]
          simp only [permIter]
          have hfin : (⟨i1.val, hi1_lt⟩ : Fin 16) = BLAKE3.perm.get k := by
            apply Fin.ext
            have hjk : (⟨j.val, hj⟩ : Fin 16) = k := Fin.ext hkj.symm
            rw [← hjk]
            exact hi1_eq
          rw [← hfin]
          simpa [ha, hi] using hp
        · have hne : j.val ≠ k.val := fun e => hkj e.symm
          rw [List.getElem?_set_ne hne]
          have hp := hcur k (by omega)
          rw [List.getElem?_eq_getElem (by scalar_tac : r.val < sched.val.length),
            Option.bind_some] at hp
          simpa [a1_post] using hp
    · have heq : j.val = 16 := by scalar_tac
      simp only [spec_ok]
      intro r' hr'
      by_cases hlt : r' < r.val
      · exact hold r' hlt
      · have hre : r' = r.val := by omega
        subst hre; exact heq ▸ hcur
  · exact ⟨by simp, hprev, fun k hk => by simp at hk⟩

private theorem msg_schedule_spec :
    compression.MSG_SCHEDULE ⦃ sched => ∀ r < 7, RowMatch sched r 16 ⦄ := by
  unfold compression.MSG_SCHEDULE
  apply WP.spec_bind (msg_schedule_loop0_spec _)
  intro sched1 hsched1
  unfold compression.MSG_SCHEDULE_loop1
  apply loop.spec_decr_nat (fun p => 7 - p.2.val)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ 7 ∧ ∀ r' < p.2.val, RowMatch p.1 r' 16)
  · rintro ⟨sched, r⟩ ⟨hlo, hhi, hrows⟩
    dsimp only at hlo hhi hrows
    simp only [compression.MSG_SCHEDULE_loop1.body]
    split
    · have hr7 : r.val < 7 := by scalar_tac
      apply WP.spec_bind (msg_schedule_loop1_loop0_spec sched r hlo hr7 hrows)
      intro sched2 hsched2
      step*
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      intro r' hr'
      exact hsched2 r' (by scalar_tac)
    · have heq : r.val = 7 := by scalar_tac
      simp only [spec_ok]
      exact heq ▸ hrows
  · refine ⟨by simp, by simp, fun r' hr' => ?_⟩
    have hr0 : r' = 0 := by scalar_tac
    subst hr0; exact hsched1

private def halfUpdates (s : Buffer) (a b c d : Usize)
    (m rd rb : U32) : Result Buffer := do
  let i ← Array.index_usize s a
  let i1 ← Array.index_usize s b
  let i2 ← lift (core.num.U32.wrapping_add i i1)
  let i3 ← lift (core.num.U32.wrapping_add i2 m)
  let s1 ← Array.update s a i3
  let i4 ← Array.index_usize s1 d
  let i5 ← Array.index_usize s1 a
  let i6 ← lift (i4 ^^^ i5)
  let i7 ← lift (core.num.U32.rotate_right i6 rd)
  let s2 ← Array.update s1 d i7
  let i8 ← Array.index_usize s2 c
  let i9 ← Array.index_usize s2 d
  let i10 ← lift (core.num.U32.wrapping_add i8 i9)
  let s3 ← Array.update s2 c i10
  let i11 ← Array.index_usize s3 b
  let i12 ← Array.index_usize s3 c
  let i13 ← lift (i11 ^^^ i12)
  let i14 ← lift (core.num.U32.rotate_right i13 rb)
  Array.update s3 b i14

private theorem halfUpdates_spec (s : Buffer) (a b c d : Usize) (m rd rb : U32)
    (k : BLAKE3.Slots)
    (ha : a.val = k.1.val) (hb : b.val = k.2.1.val)
    (hc : c.val = k.2.2.1.val) (hd : d.val = k.2.2.2.val)
    (hab : k.1 ≠ k.2.1) (hac : k.1 ≠ k.2.2.1) (had : k.1 ≠ k.2.2.2)
    (hbc : k.2.1 ≠ k.2.2.1) (hbd : k.2.1 ≠ k.2.2.2) (hcd : k.2.2.1 ≠ k.2.2.2) :
    halfUpdates s a b c d m rd rb ⦃ s' =>
      stateOf s' = BLAKE3.advance (stateOf s) ⟨k, m.bv, rd.val, rb.val⟩ ⦄ := by
  have ha16 : a.val < 16 := ha ▸ k.1.isLt
  have hb16 : b.val < 16 := hb ▸ k.2.1.isLt
  have hc16 : c.val < 16 := hc ▸ k.2.2.1.isLt
  have hd16 : d.val < 16 := hd ▸ k.2.2.2.isLt
  have ne_ab : a.val ≠ b.val := fun e => hab (Fin.ext (ha ▸ hb ▸ e))
  have ne_ac : a.val ≠ c.val := fun e => hac (Fin.ext (ha ▸ hc ▸ e))
  have ne_ad : a.val ≠ d.val := fun e => had (Fin.ext (ha ▸ hd ▸ e))
  have ne_bc : b.val ≠ c.val := fun e => hbc (Fin.ext (hb ▸ hc ▸ e))
  have ne_bd : b.val ≠ d.val := fun e => hbd (Fin.ext (hb ▸ hd ▸ e))
  have ne_cd : c.val ≠ d.val := fun e => hcd (Fin.ext (hc ▸ hd ▸ e))
  unfold halfUpdates
  step*
  have h_i : i.bv = stateOf s k.1 := by
    simp only [i_post, stateOf]; congr 2
  have h_i1 : i1.bv = stateOf s k.2.1 := by
    simp only [i1_post, stateOf]; congr 2
  have h_i3 : i3.bv = stateOf s k.1 + stateOf s k.2.1 + m.bv := by
    rw [i3_post, i2_post]
    change i.bv + i1.bv + m.bv = _
    rw [h_i, h_i1]
  have h_i4 : i4.bv = stateOf s k.2.2.2 := by
    simp only [i4_post, s1_post, Array.set_val_eq, List.getElem_set_ne ne_ad, stateOf]
    congr 2
  have h_i5 : i5.bv = i3.bv := by
    simp only [i5_post, s1_post, Array.set_val_eq, List.getElem_set_self]
  have h_i7 : i7.bv = (stateOf s k.2.2.2 ^^^ i3.bv).rotateRight rd.val := by
    rw [i7_post]
    exact congrArg (fun x => BitVec.rotateRight x rd.val)
      (i6_post1.trans (congrArg₂ (· ^^^ ·) h_i4 h_i5))
  have h_i8 : i8.bv = stateOf s k.2.2.1 := by
    simp only [i8_post, s2_post, s1_post, Array.set_val_eq,
      List.getElem_set_ne ne_cd.symm, List.getElem_set_ne ne_ac, stateOf]
    congr 2
  have h_i9 : i9.bv = i7.bv := by
    simp only [i9_post, s2_post, Array.set_val_eq, List.getElem_set_self]
  have h_i10 : i10.bv = stateOf s k.2.2.1 + i7.bv := by
    rw [i10_post]
    change i8.bv + i9.bv = _
    rw [h_i8, h_i9]
  have h_i11 : i11.bv = stateOf s k.2.1 := by
    simp only [i11_post, s3_post, s2_post, s1_post, Array.set_val_eq,
      List.getElem_set_ne ne_bc.symm, List.getElem_set_ne ne_bd.symm,
      List.getElem_set_ne ne_ab, stateOf]
    congr 2
  have h_i12 : i12.bv = i10.bv := by
    simp only [i12_post, s3_post, Array.set_val_eq, List.getElem_set_self]
  have h_i14 : i14.bv = (stateOf s k.2.1 ^^^ i10.bv).rotateRight rb.val := by
    rw [i14_post]
    exact congrArg (fun x => BitVec.rotateRight x rb.val)
      (i13_post1.trans (congrArg₂ (· ^^^ ·) h_i11 h_i12))
  funext idx
  simp only [stateOf, s'_post, s3_post, s2_post, s1_post, Array.set_val_eq]
  by_cases h1 : idx = k.1
  · subst h1
    simp only [BLAKE3.advance, BLAKE3.replace, ↓reduceIte, BLAKE3.half, BLAKE3.select]
    simp only [← ha, List.getElem_set_ne ne_ab.symm, List.getElem_set_ne ne_ac.symm,
      List.getElem_set_ne ne_ad.symm, List.getElem_set_self]
    exact h_i3
  · by_cases h2 : idx = k.2.1
    · subst h2
      simp only [BLAKE3.advance, BLAKE3.replace, h1, ↓reduceIte, BLAKE3.half, BLAKE3.select]
      simp only [← hb, List.getElem_set_self]
      rw [h_i14, h_i10, h_i7, h_i3]
    · by_cases h3 : idx = k.2.2.1
      · subst h3
        simp only [BLAKE3.advance, BLAKE3.replace, h1, h2, ↓reduceIte, BLAKE3.half, BLAKE3.select]
        simp only [← hc, List.getElem_set_ne ne_bc, List.getElem_set_self]
        rw [h_i10, h_i7, h_i3]
      · by_cases h4 : idx = k.2.2.2
        · subst h4
          simp only [BLAKE3.advance, BLAKE3.replace, h1, h2, h3, ↓reduceIte, BLAKE3.half, BLAKE3.select]
          simp only [← hd, List.getElem_set_ne ne_bd, List.getElem_set_ne ne_cd,
            List.getElem_set_self]
          rw [h_i7, h_i3]
        · have ne1 : a.val ≠ idx.val := fun e => h1 (Fin.ext (ha ▸ e.symm))
          have ne2 : b.val ≠ idx.val := fun e => h2 (Fin.ext (hb ▸ e.symm))
          have ne3 : c.val ≠ idx.val := fun e => h3 (Fin.ext (hc ▸ e.symm))
          have ne4 : d.val ≠ idx.val := fun e => h4 (Fin.ext (hd ▸ e.symm))
          simp only [BLAKE3.advance, BLAKE3.replace, h1, h2, h3, h4, ↓reduceIte,
            List.getElem_set_ne ne1, List.getElem_set_ne ne2,
            List.getElem_set_ne ne3, List.getElem_set_ne ne4, stateOf]

private theorem g_scalar_spec (s : Buffer) (a b c d : Usize) (mx my : U32)
    (k : BLAKE3.Slots)
    (ha : a.val = k.1.val) (hb : b.val = k.2.1.val)
    (hc : c.val = k.2.2.1.val) (hd : d.val = k.2.2.2.val)
    (hab : k.1 ≠ k.2.1) (hac : k.1 ≠ k.2.2.1) (had : k.1 ≠ k.2.2.2)
    (hbc : k.2.1 ≠ k.2.2.1) (hbd : k.2.1 ≠ k.2.2.2) (hcd : k.2.2.1 ≠ k.2.2.2) :
    compression.g_scalar s a b c d mx my ⦃ s' =>
      stateOf s' = BLAKE3.advance (BLAKE3.advance (stateOf s) ⟨k, mx.bv, 16, 12⟩) ⟨k, my.bv, 8, 7⟩ ⦄ := by
  have hfold : compression.g_scalar s a b c d mx my =
      (do
        let s4 ← halfUpdates s a b c d mx 16#u32 12#u32
        halfUpdates s4 a b c d my 8#u32 7#u32) := by
    simp only [compression.g_scalar, halfUpdates, Aeneas.Std.bind_assoc]
  rw [hfold]
  apply WP.spec_bind (halfUpdates_spec s a b c d mx 16#u32 12#u32 k ha hb hc hd hab hac had hbc hbd hcd)
  intro s4 hs4
  apply WP.spec_mono (halfUpdates_spec s4 a b c d my 8#u32 7#u32 k ha hb hc hd hab hac had hbc hbd hcd)
  intro s8 hs8
  rw [hs8, hs4]
  rfl

private def quarterRound (s m : Buffer) (sch : Aeneas.Std.Array Usize 16#usize)
    (ix iy a b c d : Usize) : Result Buffer := do
  let i ← Array.index_usize sch ix
  let mx ← Array.index_usize m i
  let i2 ← Array.index_usize sch iy
  let my ← Array.index_usize m i2
  compression.g_scalar s a b c d mx my

private theorem quarterRound_spec (s m : Buffer) (sch : Aeneas.Std.Array Usize 16#usize)
    (r : ℕ) (hsch : ∀ k : ℕ, ∀ hk : k < 16,
      (sch.val[k]'(by scalar_tac)).val = (permIter r ⟨k, hk⟩).val)
    (ix iy a b c d : Usize) (jx jy : Fin 16) (k : BLAKE3.Slots)
    (hix : ix.val = jx.val) (hiy : iy.val = jy.val)
    (ha : a.val = k.1.val) (hb : b.val = k.2.1.val)
    (hc : c.val = k.2.2.1.val) (hd : d.val = k.2.2.2.val)
    (hab : k.1 ≠ k.2.1) (hac : k.1 ≠ k.2.2.1) (had : k.1 ≠ k.2.2.2)
    (hbc : k.2.1 ≠ k.2.2.1) (hbd : k.2.1 ≠ k.2.2.2) (hcd : k.2.2.1 ≠ k.2.2.2) :
    quarterRound s m sch ix iy a b c d ⦃ s' =>
      stateOf s' = BLAKE3.advance
        (BLAKE3.advance (stateOf s) ⟨k, msgAt (stateOf m) r jx, 16, 12⟩)
        ⟨k, msgAt (stateOf m) r jy, 8, 7⟩ ⦄ := by
  have hx16 : ix.val < 16 := hix ▸ jx.isLt
  have hy16 : iy.val < 16 := hiy ▸ jy.isLt
  unfold quarterRound
  step as ⟨i, hi⟩
  have hi_val : i.val = (permIter r jx).val := by
    rw [hi]; simpa [hix] using hsch ix.val hx16
  have hi16 : i.val < 16 := hi_val ▸ (permIter r jx).isLt
  step as ⟨mx, hmx⟩
  step as ⟨i2, hi2⟩
  have hi2_val : i2.val = (permIter r jy).val := by
    rw [hi2]; simpa [hiy] using hsch iy.val hy16
  have hi2_16 : i2.val < 16 := hi2_val ▸ (permIter r jy).isLt
  step as ⟨my, hmy⟩
  apply WP.spec_mono (g_scalar_spec s a b c d mx my k ha hb hc hd hab hac had hbc hbd hcd)
  intro s' hs'
  have hmx_eq : mx.bv = msgAt (stateOf m) r jx := by
    rw [msgAt_eq, hmx, stateOf]; congr 2
  have hmy_eq : my.bv = msgAt (stateOf m) r jy := by
    rw [msgAt_eq, hmy, stateOf]; congr 2
  rw [hs', hmx_eq, hmy_eq]

private theorem round_scalar_spec (s m : Buffer) (sch : Aeneas.Std.Array Usize 16#usize)
    (r : ℕ) (hsch : ∀ k : ℕ, ∀ hk : k < 16,
      (sch.val[k]'(by scalar_tac)).val = (permIter r ⟨k, hk⟩).val) :
    compression.round_scalar s m sch ⦃ s' =>
      stateOf s' = (BLAKE3.roundOps (msgAt (stateOf m) r)).foldl BLAKE3.advance (stateOf s) ⦄ := by
  have hfold : compression.round_scalar s m sch = (do
      let s1 ← quarterRound s m sch 0#usize 1#usize 0#usize 4#usize 8#usize 12#usize
      let s2 ← quarterRound s1 m sch 2#usize 3#usize 1#usize 5#usize 9#usize 13#usize
      let s3 ← quarterRound s2 m sch 4#usize 5#usize 2#usize 6#usize 10#usize 14#usize
      let s4 ← quarterRound s3 m sch 6#usize 7#usize 3#usize 7#usize 11#usize 15#usize
      let s5 ← quarterRound s4 m sch 8#usize 9#usize 0#usize 5#usize 10#usize 15#usize
      let s6 ← quarterRound s5 m sch 10#usize 11#usize 1#usize 6#usize 11#usize 12#usize
      let s7 ← quarterRound s6 m sch 12#usize 13#usize 2#usize 7#usize 8#usize 13#usize
      quarterRound s7 m sch 14#usize 15#usize 3#usize 4#usize 9#usize 14#usize) := by
    simp only [compression.round_scalar, quarterRound, Aeneas.Std.bind_assoc]
  rw [hfold]
  apply WP.spec_bind (quarterRound_spec s m sch r hsch 0#usize 1#usize 0#usize 4#usize 8#usize 12#usize
    0 1 (0, 4, 8, 12) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro s1 hs1
  apply WP.spec_bind (quarterRound_spec s1 m sch r hsch 2#usize 3#usize 1#usize 5#usize 9#usize 13#usize
    2 3 (1, 5, 9, 13) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro s2 hs2
  apply WP.spec_bind (quarterRound_spec s2 m sch r hsch 4#usize 5#usize 2#usize 6#usize 10#usize 14#usize
    4 5 (2, 6, 10, 14) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro s3 hs3
  apply WP.spec_bind (quarterRound_spec s3 m sch r hsch 6#usize 7#usize 3#usize 7#usize 11#usize 15#usize
    6 7 (3, 7, 11, 15) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro s4 hs4
  apply WP.spec_bind (quarterRound_spec s4 m sch r hsch 8#usize 9#usize 0#usize 5#usize 10#usize 15#usize
    8 9 (0, 5, 10, 15) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro s5 hs5
  apply WP.spec_bind (quarterRound_spec s5 m sch r hsch 10#usize 11#usize 1#usize 6#usize 11#usize 12#usize
    10 11 (1, 6, 11, 12) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro s6 hs6
  apply WP.spec_bind (quarterRound_spec s6 m sch r hsch 12#usize 13#usize 2#usize 7#usize 8#usize 13#usize
    12 13 (2, 7, 8, 13) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro s7 hs7
  apply WP.spec_mono (quarterRound_spec s7 m sch r hsch 14#usize 15#usize 3#usize 4#usize 9#usize 14#usize
    14 15 (3, 4, 9, 14) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro s8 hs8
  rw [hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
  rfl

private theorem rounds_spec (cv : CV) (m : Buffer) (counter : U64) (block_len flags : U32) :
    compression.rounds cv m counter block_len flags ⦃ s =>
      stateOf s = (BLAKE3.schedule 7 (stateOf m)).foldl BLAKE3.advance
        (BLAKE3.initial (cvOf cv) (BitVec.ofNat 32 counter.val)
          (BitVec.ofNat 32 (counter.val >>> 32)) block_len.bv flags.bv) ⦄ := by
  unfold compression.rounds
  have hiv_len : compression.IV.val.length = 8 := compression.IV.property
  step as ⟨c0, hc0⟩
  step as ⟨c1, hc1⟩
  step as ⟨c2, hc2⟩
  step as ⟨c3, hc3⟩
  step as ⟨c4, hc4⟩
  step as ⟨c5, hc5⟩
  step as ⟨c6, hc6⟩
  step as ⟨c7, hc7⟩
  step as ⟨iv0, hiv0⟩
  step as ⟨iv1, hiv1⟩
  step as ⟨iv2, hiv2⟩
  step as ⟨iv3, hiv3⟩
  step as ⟨lo, hlo⟩
  step as ⟨hi64, hhi64⟩
  step as ⟨hi, hhi⟩
  let s0 := Array.make 16#usize
    [c0, c1, c2, c3, c4, c5, c6, c7, iv0, iv1, iv2, iv3, lo, hi, block_len, flags]
  have hs0 : stateOf s0 = BLAKE3.initial (cvOf cv) (BitVec.ofNat 32 counter.val)
      (BitVec.ofNat 32 (counter.val >>> 32)) block_len.bv flags.bv := by
    have hlo_bv : lo.bv = BitVec.ofNat 32 counter.val := by
      apply BitVec.eq_of_toNat_eq
      simp [hlo]
    have hhi_bv : hi.bv = BitVec.ofNat 32 (counter.val >>> 32) := by
      apply BitVec.eq_of_toNat_eq
      simp [hhi, hhi64, Nat.shiftRight_eq_div_pow]
    have hiv0' : iv0 = 1779033703#u32 := by revert hiv0; unfold compression.IV; simp
    have hiv1' : iv1 = 3144134277#u32 := by revert hiv1; unfold compression.IV; simp
    have hiv2' : iv2 = 1013904242#u32 := by revert hiv2; unfold compression.IV; simp
    have hiv3' : iv3 = 2773480762#u32 := by revert hiv3; unfold compression.IV; simp
    funext idx
    fin_cases idx <;>
      simp [s0, stateOf, cvOf, BLAKE3.initial, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
        hiv0', hiv1', hiv2', hiv3', hlo_bv, hhi_bv] <;> rfl
  unfold compression.rounds_loop
  rw [schedule_split]
  apply loop.spec_decr_nat (fun p => 7 - p.2.val)
    (fun p => p.2.val ≤ 7 ∧
      stateOf p.1 = (((List.range p.2.val).map fun r =>
        BLAKE3.roundOps (msgAt (stateOf m) r)).flatten).foldl BLAKE3.advance (stateOf s0))
  · rintro ⟨s, r⟩ ⟨hr_le, hst⟩
    dsimp only at hr_le hst
    simp only [compression.rounds_loop.body]
    split
    · have hr7 : r.val < 7 := by scalar_tac
      apply WP.spec_bind msg_schedule_spec
      intro sched hsched
      step as ⟨sch, hsch⟩
      have hsch_row : ∀ k : ℕ, ∀ hk : k < 16,
          (sch.val[k]'(by scalar_tac)).val = (permIter r.val ⟨k, hk⟩).val := by
        intro k hk
        simpa [hsch] using rowMatch_get sched hr7 (hsched r.val hr7) ⟨k, hk⟩
      apply WP.spec_bind (round_scalar_spec s m sch r.val hsch_row)
      intro s1 hs1
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hs1, hst, r1_post, List.range_succ, List.map_append, List.flatten_append,
        List.foldl_append]
      simp
    · have heq : r.val = 7 := by scalar_tac
      simp only [spec_ok]
      rw [← hs0, ← heq]
      exact hst
  · exact ⟨by simp, rfl⟩

theorem compress_cv_eq (cv : CV) (m : Buffer) (counter : U64) (block_len flags : U32) :
    compression.compress_cv cv m counter block_len flags ⦃ out =>
      cvOf out = BLAKE3.compress (cvOf cv) (stateOf m)
        (BitVec.ofNat 32 counter.val) (BitVec.ofNat 32 (counter.val >>> 32))
        block_len.bv flags.bv ⦄ := by
  unfold compression.compress_cv
  apply WP.spec_bind (rounds_spec cv m counter block_len flags)
  intro s hs
  unfold compression.compress_cv_loop
  apply loop.spec_decr_nat (fun p => 8 - p.2.val)
    (fun p => p.2.val ≤ 8 ∧ ∀ j : Fin 8, j.val < p.2.val →
      cvOf p.1 j = BLAKE3.digest (stateOf s) j)
  · rintro ⟨out, i⟩ ⟨hle, hdone⟩
    dsimp only at hle hdone
    simp only [compression.compress_cv_loop.body]
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [i5_post] at hj
      by_cases hji : j.val = i.val
      · simp only [cvOf, a_post, Array.set_val_eq, hji, List.getElem_set_self]
        refine i4_post1.trans ?_
        have h1' : i1.bv = stateOf s (Fin.ofNat 16 j.val) := by
          simp only [i1_post, stateOf, hji, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 16)]
        have h3' : i3.bv = stateOf s (Fin.ofNat 16 (j.val + 8)) := by
          simp only [i3_post, i2_post, stateOf, hji, Fin.val_ofNat,
            Nat.mod_eq_of_lt (by omega : i.val + 8 < 16)]
        exact congrArg₂ (· ^^^ ·) h1' h3'
      · have hne : i.val ≠ j.val := fun e => hji e.symm
        simpa [cvOf, a_post, Array.set_val_eq, List.getElem_set_ne hne] using hdone j (by omega)
    · have heq : i.val = 8 := by scalar_tac
      simp only [spec_ok]
      funext j
      rw [hdone j (by omega), hs]
      rfl
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- Wide 16-word XOF output of one BLAKE3 compression call. The low eight
words match `BLAKE3.compress`; the high eight words XOR the second half of
the 7-round state with the input chaining value. -/
def blake3Xof (cv : Fin 8 → BLAKE3.Word) (m : BLAKE3.State)
    (lo hi len flags : BLAKE3.Word) : BLAKE3.State :=
  let s := (BLAKE3.schedule 7 m).foldl BLAKE3.advance (BLAKE3.initial cv lo hi len flags)
  fun i => if h : i.val < 8 then BLAKE3.digest s ⟨i.val, h⟩
           else s i ^^^ cv ⟨i.val - 8, by omega⟩

theorem compress_xof_eq (cv : CV) (m : Buffer) (counter : U64) (block_len flags : U32) :
    compression.compress_xof cv m counter block_len flags ⦃ out =>
      stateOf out = blake3Xof (cvOf cv) (stateOf m)
        (BitVec.ofNat 32 counter.val) (BitVec.ofNat 32 (counter.val >>> 32))
        block_len.bv flags.bv ⦄ := by
  unfold compression.compress_xof
  apply WP.spec_bind (rounds_spec cv m counter block_len flags)
  intro s hs
  let target := blake3Xof (cvOf cv) (stateOf m)
    (BitVec.ofNat 32 counter.val) (BitVec.ofNat 32 (counter.val >>> 32))
    block_len.bv flags.bv
  unfold compression.compress_xof_loop
  apply loop.spec_decr_nat (fun p => 8 - p.2.val)
    (fun p => p.2.val ≤ 8 ∧
      (∀ k : Fin 8, k.val < p.2.val →
        stateOf p.1 ⟨k.val, by omega⟩ = target ⟨k.val, by omega⟩ ∧
        stateOf p.1 ⟨k.val + 8, by omega⟩ = target ⟨k.val + 8, by omega⟩) ∧
      (∀ k : Fin 8, p.2.val ≤ k.val →
        stateOf p.1 ⟨k.val, by omega⟩ = stateOf s ⟨k.val, by omega⟩ ∧
        stateOf p.1 ⟨k.val + 8, by omega⟩ = stateOf s ⟨k.val + 8, by omega⟩))
  · rintro ⟨cur, i⟩ ⟨hle, hdone, hrem⟩
    dsimp only at hle hdone hrem
    simp only [compression.compress_xof_loop.body]
    split
    · have hi8 : i.val < 8 := by scalar_tac
      have hcur_i := hrem ⟨i.val, hi8⟩ le_rfl
      step*
      refine ⟨by scalar_tac, fun k hk => ?_, fun k hk => ?_, by scalar_tac⟩
      · rw [i8_post] at hk
        by_cases hki : k.val = i.val
        · have h_i3 : i3.bv = stateOf s ⟨i.val, by omega⟩ := by
            rw [← hcur_i.1, i3_post]; rfl
          have h_i2 : i2.bv = stateOf s ⟨i.val + 8, by omega⟩ := by
            rw [← hcur_i.2, i2_post, stateOf]; simp [i1_post]
          have h_i6 : i6.bv = stateOf s ⟨i.val + 8, by omega⟩ := by
            rw [← h_i2]
            simp [i6_post, s1_post, Array.set_val_eq,
              List.getElem_set_ne (by scalar_tac : i.val ≠ i1.val), i2_post]
          have h_i5 : i5.bv = cvOf cv ⟨i.val, hi8⟩ := by
            simp [i5_post, cvOf]
          constructor
          · simp only [a_post, s1_post, stateOf, Array.set_val_eq, hki, i1_post,
              List.getElem_set_ne (by omega : i.val + 8 ≠ i.val), List.getElem_set_self]
            refine i4_post1.trans ((congrArg₂ (· ^^^ ·) h_i3 h_i2).trans ?_)
            dsimp only [target, blake3Xof, BLAKE3.digest]
            rw [← hs, dite_eq_left hi8]
            have hf1 : Fin.ofNat 16 i.val = ⟨i.val, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            have hf2 : Fin.ofNat 16 (i.val + 8) = ⟨i.val + 8, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hf1, hf2]
          · have hget : stateOf a ⟨k.val + 8, by omega⟩ = i7.bv := by
              simp only [a_post, stateOf, Array.set_val_eq, hki]
              have hlen : i.val + 8 < (s1.val.set i1.val i7).length := by
                rw [List.length_set]; scalar_tac
              have helem : (s1.val.set i1.val i7)[i.val + 8]'hlen = i7 := by
                simp [i1_post]
              exact congrArg UScalar.bv helem
            rw [hget]
            refine i7_post1.trans ((congrArg₂ (· ^^^ ·) h_i6 h_i5).trans ?_)
            dsimp only [target, blake3Xof]
            rw [← hs, dite_eq_right (by omega : ¬(k.val + 8 < 8))]
            simp [hki]
        · have hne_lo : i.val ≠ k.val := fun e => hki e.symm
          have hne_hi : i1.val ≠ k.val := by rw [i1_post]; omega
          have hne_lo8 : i.val ≠ k.val + 8 := by omega
          have hne_hi8 : i1.val ≠ k.val + 8 := by rw [i1_post]; omega
          have prev := hdone k (by omega)
          constructor
          · simpa [a_post, s1_post, stateOf, Array.set_val_eq,
              List.getElem_set_ne hne_hi, List.getElem_set_ne hne_lo] using prev.1
          · simpa [a_post, s1_post, stateOf, Array.set_val_eq,
              List.getElem_set_ne hne_hi8, List.getElem_set_ne hne_lo8] using prev.2
      · rw [i8_post] at hk
        have hne_lo : i.val ≠ k.val := by omega
        have hne_hi : i1.val ≠ k.val := by rw [i1_post]; omega
        have hne_lo8 : i.val ≠ k.val + 8 := by omega
        have hne_hi8 : i1.val ≠ k.val + 8 := by rw [i1_post]; omega
        have prev := hrem k (by omega)
        constructor
        · simpa [a_post, s1_post, stateOf, Array.set_val_eq,
            List.getElem_set_ne hne_hi, List.getElem_set_ne hne_lo] using prev.1
        · simpa [a_post, s1_post, stateOf, Array.set_val_eq,
            List.getElem_set_ne hne_hi8, List.getElem_set_ne hne_lo8] using prev.2
    · have heq : i.val = 8 := by scalar_tac
      simp only [spec_ok]
      funext idx
      by_cases hlt : idx.val < 8
      · exact (hdone ⟨idx.val, hlt⟩ (by omega)).1
      · have hsub : idx.val - 8 < 8 := by omega
        have hpair := (hdone ⟨idx.val - 8, hsub⟩ (by omega)).2
        rw [show idx = ⟨(idx.val - 8) + 8, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact hpair
  · exact ⟨by simp, fun k hk => by simp at hk, fun _ _ => ⟨rfl, rfl⟩⟩

/-! ### 3. Connection to the Raw Oracle `Channel.Table` (`Key → Answer`) -/

def digestLimbs (d : Security.Digest) : Fin 4 → Limb :=
  ![(halves d.1).1, (halves d.1).2, (halves d.2).1, (halves d.2).2]

def digestWords (d : Security.Digest) (i : Fin 8) : BLAKE3.Word :=
  let x := (digestLimbs d ⟨i.val / 2, by omega⟩).val
  BitVec.ofNat 32 (if i.val % 2 = 0 then x % 2^32 else x / 2^32)

def streamWords (s : Security.Answer) (i : Fin 16) : BLAKE3.Word :=
  let x := (eight s ⟨i.val / 2, by omega⟩).val
  BitVec.ofNat 32 (if i.val % 2 = 0 then x % 2^32 else x / 2^32)

def wordsStream (w : BLAKE3.State) : Security.Answer :=
  eight.symm fun j =>
    Fin.ofNat _ ((w ⟨2 * j.val, by omega⟩).toNat |||
      ((w ⟨2 * j.val + 1, by omega⟩).toNat <<< 32))

/-- Concrete BLAKE3 compression oracle realizing `Channel.Table` (`Key → Answer`). -/
def blake3Table (q : Security.Key) : Security.Answer :=
  let (cv, blk, counter, len, flags) := q
  wordsStream (blake3Xof (digestWords cv) (streamWords blk)
    (BitVec.ofNat 32 counter.toNat) (BitVec.ofNat 32 (counter.toNat >>> 32))
    len flags)

private theorem pair_eq_linear (lo hi : U32) :
    pair lo hi = lo.val + 2^32 * hi.val := by
  have hlo : lo.val < 2^32 := lo.bv.isLt
  rw [pair, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hlo,
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

private theorem pair_lt (lo hi : U32) : pair lo hi < 2^64 := by
  have hlo : lo.val < 2^32 := lo.bv.isLt
  have hhi : hi.val < 2^32 := hi.bv.isLt
  rw [pair_eq_linear]; omega

private theorem limb_split (lo hi : U32) :
    (pair lo hi) % 2^32 = lo.val ∧ (pair lo hi) / 2^32 = hi.val := by
  have hlo : lo.val < 2^32 := lo.bv.isLt
  have hhi : hi.val < 2^32 := hi.bv.isLt
  rw [pair_eq_linear]; omega

private theorem digestWords_digest (cv : CV) :
    digestWords (Positions.digest cv) = cvOf cv := by
  funext i
  have hcv : cv.val.length = 8 := cv.property
  have hlimb (j : Fin 4) : (digestLimbs (Positions.digest cv) j).val =
      pair (cv.val[2 * j.val]'(by omega)) (cv.val[2 * j.val + 1]'(by omega)) := by
    fin_cases j <;> simp only [digestLimbs, Positions.digest, Equiv.apply_symm_apply]
    · exact Nat.mod_eq_of_lt (pair_lt _ _)
    · exact Nat.mod_eq_of_lt (pair_lt _ _)
    · change (cvLimb cv 2).val = _; exact Nat.mod_eq_of_lt (pair_lt _ _)
    · change (cvLimb cv 3).val = _; exact Nat.mod_eq_of_lt (pair_lt _ _)
  simp only [digestWords, hlimb, cvOf]
  have hsp := limb_split (cv.val[2 * (i.val / 2)]'(by omega))
    (cv.val[2 * (i.val / 2) + 1]'(by omega))
  by_cases heven : i.val % 2 = 0
  · rw [ite_eq_left heven, hsp.1]
    have hidx : 2 * (i.val / 2) = i.val := by omega
    simp [hidx]
  · rw [ite_eq_right heven, hsp.2]
    have hidx : 2 * (i.val / 2) + 1 = i.val := by omega
    simp [hidx]

private theorem streamWords_readBlock (m : Buffer) :
    streamWords (Framing.readBlock m) = stateOf m := by
  funext i
  have hm : m.val.length = 16 := m.property
  have hlimb (j : Fin 8) : (eight (Framing.readBlock m) j).val =
      pair (m.val[2 * j.val]'(by omega)) (m.val[2 * j.val + 1]'(by omega)) := by
    simp only [Framing.readBlock, Equiv.apply_symm_apply, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (pair_lt _ _)
  simp only [streamWords, hlimb, stateOf]
  have hsp := limb_split (m.val[2 * (i.val / 2)]'(by omega))
    (m.val[2 * (i.val / 2) + 1]'(by omega))
  by_cases heven : i.val % 2 = 0
  · rw [ite_eq_left heven, hsp.1]
    have hidx : 2 * (i.val / 2) = i.val := by omega
    simp [hidx]
  · rw [ite_eq_right heven, hsp.2]
    have hidx : 2 * (i.val / 2) + 1 = i.val := by omega
    simp [hidx]

private theorem encode_wordsStream (w : BLAKE3.State) :
    stateOf (Positions.encode (wordsStream w)) = w := by
  funext i
  have hlimb (j : Fin 8) : (eight (wordsStream w) j).val =
      pair ⟨w ⟨2 * j.val, by omega⟩⟩ ⟨w ⟨2 * j.val + 1, by omega⟩⟩ := by
    have hj0 : 2 * j.val < 16 := by omega
    have hj1 : 2 * j.val + 1 < 16 := by omega
    simp only [wordsStream, Equiv.apply_symm_apply, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (pair_lt ⟨w ⟨2 * j.val, hj0⟩⟩ ⟨w ⟨2 * j.val + 1, hj1⟩⟩)
  simp only [stateOf, Positions.encode, Array.make_val, List.getElem_ofFn, hlimb]
  have hsp := limb_split ⟨w ⟨2 * (i.val / 2), by omega⟩⟩ ⟨w ⟨2 * (i.val / 2) + 1, by omega⟩⟩
  apply BitVec.eq_of_toNat_eq
  change (U32.ofNatCore (if i.val % 2 = 0
      then pair ⟨w ⟨2 * (i.val / 2), by omega⟩⟩ ⟨w ⟨2 * (i.val / 2) + 1, by omega⟩⟩ % 2^32
      else pair ⟨w ⟨2 * (i.val / 2), by omega⟩⟩ ⟨w ⟨2 * (i.val / 2) + 1, by omega⟩⟩ / 2^32) _).val =
    (w i).toNat
  rw [U32.ofNatCore_val_eq]
  by_cases heven : i.val % 2 = 0
  · rw [ite_eq_left heven, hsp.1]
    change (w ⟨2 * (i.val / 2), by omega⟩).toNat = (w i).toNat
    exact congrArg (fun idx => (w idx).toNat) (Fin.ext (by dsimp; omega))
  · rw [ite_eq_right heven, hsp.2]
    change (w ⟨2 * (i.val / 2) + 1, by omega⟩).toNat = (w i).toNat
    exact congrArg (fun idx => (w idx).toNat) (Fin.ext (by dsimp; omega))

theorem compress_xof_table (cv : CV) (m : Buffer) (counter : U64) (block_len flags : U32) :
    compression.compress_xof cv m counter block_len flags ⦃ out =>
      out = Positions.encode (blake3Table (Framing.rawKey (cv, m, counter, block_len, flags))) ⦄ := by
  apply WP.spec_mono (compress_xof_eq cv m counter block_len flags)
  intro out hout
  have htarget : stateOf (Positions.encode
      (blake3Table (Framing.rawKey (cv, m, counter, block_len, flags)))) = stateOf out := by
    simp only [blake3Table, Framing.rawKey, encode_wordsStream,
      digestWords_digest, streamWords_readBlock, hout]
    rfl
  apply array_ext
  apply List.ext_getElem (by simp [out.property, (Positions.encode _).property])
  intro idx h1 h2
  have hi16 : idx < 16 := by rw [out.property] at h1; exact h1
  have hword := congrFun htarget ⟨idx, hi16⟩
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hword.symm)

theorem compress_cv_table (cv : CV) (m : Buffer) (counter : U64) (block_len flags : U32) :
    compression.compress_cv cv m counter block_len flags ⦃ out =>
      out = Framing.first (blake3Table (Framing.rawKey (cv, m, counter, block_len, flags))) ⦄ := by
  apply WP.spec_mono (compress_cv_eq cv m counter block_len flags)
  intro out hout
  let q := Framing.rawKey (cv, m, counter, block_len, flags)
  have hb3 : blake3Table q = wordsStream (blake3Xof (cvOf cv) (stateOf m)
      (BitVec.ofNat 32 counter.val) (BitVec.ofNat 32 (counter.val >>> 32))
      block_len.bv flags.bv) := by
    simp only [q, blake3Table, Framing.rawKey, digestWords_digest, streamWords_readBlock]
    rfl
  have henc := encode_wordsStream (blake3Xof (cvOf cv) (stateOf m)
    (BitVec.ofNat 32 counter.val) (BitVec.ofNat 32 (counter.val >>> 32))
    block_len.bv flags.bv)
  apply array_ext
  apply List.ext_getElem (by simp [out.property, (Framing.first _).property])
  intro idx h1 h2
  have hi8 : idx < 8 := by rw [out.property] at h1; exact h1
  have hword1 := congrFun hout ⟨idx, hi8⟩
  have hword2 := congrFun henc ⟨idx, by omega⟩
  apply UScalar.eq_of_val_eq
  have hlhs : (out.val[idx]'h1).val = (cvOf out ⟨idx, hi8⟩).toNat := rfl
  have hrhs : ((Framing.first (blake3Table q)).val[idx]'h2).val =
      (stateOf (Positions.encode (blake3Table q)) ⟨idx, by omega⟩).toNat := by
    simp [Framing.first, stateOf]
  rw [hlhs, hrhs, hb3, hword1, hword2]
  simp [blake3Xof, hi8]
  rfl

end Ironwood.Verifier.Rust.Compression
