import Rust.Digests
import Boundary.Compression.OuterLevel

/-! Interpret each Merkle digest as two little-endian field-sized words.
A parent appends exactly one compression request to the caller's trace. -/
noncomputable section
namespace Ironwood.Verifier.Rust.OuterMerkle
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.compression epoch_joinsplit.codec
open epoch_joinsplit.commitment.merkle epoch_joinsplit.commitment.merkle.blake3
open DriftLab Binary
open Ironwood.Security (Game Key Digest)
open Ironwood.Boundary Simulator Simulator.Flow
open CompressionWords (CV Buffer cvLimb)
open Framing (bytes first readBlock)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def toDigest (a : Aeneas.Std.Array U8 32#usize) : Digest :=
  Channel.seed (bytes a.val)

private theorem array_ext {α : Type} {n : Usize} (a b : Aeneas.Std.Array α n)
    (h : a.val = b.val) : a = b := by
  rcases a with ⟨la⟩
  rcases b with ⟨lb⟩
  have heq := Data.ListN.ListN.toList_inj la lb h
  subst heq
  rfl

private theorem extract_append_lo (n m s w : ℕ) (lo : BitVec n) (hi : BitVec m)
    (h : s + w ≤ n) :
    (hi ++ lo).extractLsb' s w = lo.extractLsb' s w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [BitVec.getLsbD_append, hi', show s + i < n by omega]

private theorem extract_append_hi (n m s w : ℕ) (lo : BitVec n) (hi : BitVec m)
    (hge : n ≤ s) (hle : s + w ≤ n + m) :
    (hi ++ lo).extractLsb' s w = hi.extractLsb' (s - n) w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have hlt : ¬(s + i < n) := by omega
  simp [BitVec.getLsbD_append, hi', hlt, show s + i - n = s - n + i by omega,
    show s - n + i < m by omega]

private theorem extract_self {n : ℕ} (x : BitVec n) : x.extractLsb' 0 n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem u32_append_toNat (lo hi : BitVec 32) :
    lo.toNat ||| (hi.toNat <<< 32) = (hi ++ lo).toNat := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq,
    BitVec.toNat_append_eq_mul_add, Nat.mul_comm]

private theorem limb_bitvec_eq (xs : Channel.Bytes) (k : ℕ) :
    BitVec.ofFin (Channel.limb xs k) = Channel.u32 xs (2 * k + 1) ++ Channel.u32 xs (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  change (Channel.limb xs k).val = _
  simp only [Channel.limb, Fin.val_ofNat, u32_append_toNat]
  exact Nat.mod_eq_of_lt (BitVec.isLt _)

private theorem le64_u32_pair (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Entry.le64 ((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0)) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  let lo : BitVec 32 := b3 ++ b2 ++ b1 ++ b0
  let hi : BitVec 32 := b7 ++ b6 ++ b5 ++ b4
  have hlo0 : lo.extractLsb' 0 8 = b0 := by
    dsimp only [lo]
    rw [extract_append_lo 8 24 0 8 b0 (b3 ++ b2 ++ b1) (by omega), extract_self]
  have hlo1 : lo.extractLsb' 8 8 = b1 := by
    dsimp only [lo]
    rw [extract_append_hi 8 24 8 8 b0 (b3 ++ b2 ++ b1) (by omega) (by omega),
      show 8 - 8 = 0 from rfl,
      extract_append_lo 8 16 0 8 b1 (b3 ++ b2) (by omega), extract_self]
  have hlo2 : lo.extractLsb' 16 8 = b2 := by
    dsimp only [lo]
    rw [extract_append_hi 8 24 16 8 b0 (b3 ++ b2 ++ b1) (by omega) (by omega),
      show 16 - 8 = 8 from rfl,
      extract_append_hi 8 16 8 8 b1 (b3 ++ b2) (by omega) (by omega),
      show 8 - 8 = 0 from rfl,
      extract_append_lo 8 8 0 8 b2 b3 (by omega), extract_self]
  have hlo3 : lo.extractLsb' 24 8 = b3 := by
    dsimp only [lo]
    rw [extract_append_hi 8 24 24 8 b0 (b3 ++ b2 ++ b1) (by omega) (by omega),
      show 24 - 8 = 16 from rfl,
      extract_append_hi 8 16 16 8 b1 (b3 ++ b2) (by omega) (by omega),
      show 16 - 8 = 8 from rfl,
      extract_append_hi 8 8 8 8 b2 b3 (by omega) (by omega),
      show 8 - 8 = 0 from rfl, extract_self]
  have hhi0 : hi.extractLsb' 0 8 = b4 := by
    dsimp only [hi]
    rw [extract_append_lo 8 24 0 8 b4 (b7 ++ b6 ++ b5) (by omega), extract_self]
  have hhi1 : hi.extractLsb' 8 8 = b5 := by
    dsimp only [hi]
    rw [extract_append_hi 8 24 8 8 b4 (b7 ++ b6 ++ b5) (by omega) (by omega),
      show 8 - 8 = 0 from rfl,
      extract_append_lo 8 16 0 8 b5 (b7 ++ b6) (by omega), extract_self]
  have hhi2 : hi.extractLsb' 16 8 = b6 := by
    dsimp only [hi]
    rw [extract_append_hi 8 24 16 8 b4 (b7 ++ b6 ++ b5) (by omega) (by omega),
      show 16 - 8 = 8 from rfl,
      extract_append_hi 8 16 8 8 b5 (b7 ++ b6) (by omega) (by omega),
      show 8 - 8 = 0 from rfl,
      extract_append_lo 8 8 0 8 b6 b7 (by omega), extract_self]
  have hhi3 : hi.extractLsb' 24 8 = b7 := by
    dsimp only [hi]
    rw [extract_append_hi 8 24 24 8 b4 (b7 ++ b6 ++ b5) (by omega) (by omega),
      show 24 - 8 = 16 from rfl,
      extract_append_hi 8 16 16 8 b5 (b7 ++ b6) (by omega) (by omega),
      show 16 - 8 = 8 from rfl,
      extract_append_hi 8 8 8 8 b6 b7 (by omega) (by omega),
      show 8 - 8 = 0 from rfl, extract_self]
  change Entry.le64 (hi ++ lo) = _
  simp only [Entry.le64, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    Nat.mul_zero, Nat.mul_succ]
  rw [extract_append_lo 32 32 0 8 lo hi (by omega),
    extract_append_lo 32 32 8 8 lo hi (by omega),
    extract_append_lo 32 32 16 8 lo hi (by omega),
    extract_append_lo 32 32 24 8 lo hi (by omega),
    extract_append_hi 32 32 32 8 lo hi (by omega) (by omega),
    extract_append_hi 32 32 40 8 lo hi (by omega) (by omega),
    extract_append_hi 32 32 48 8 lo hi (by omega) (by omega),
    extract_append_hi 32 32 56 8 lo hi (by omega) (by omega)]
  simp only [show 32 - 32 = 0 from rfl, show 40 - 32 = 8 from rfl,
    show 48 - 32 = 16 from rfl, show 56 - 32 = 24 from rfl,
    hlo0, hlo1, hlo2, hlo3, hhi0, hhi1, hhi2, hhi3]

private theorem le64_limb_slice (xs : Channel.Bytes) (k : ℕ) (hk : 8 * k + 8 ≤ xs.length) :
    Entry.le64 (BitVec.ofFin (Channel.limb xs k)) = (xs.drop (8 * k)).take 8 := by
  rw [limb_bitvec_eq]
  have hget (m : ℕ) (hm : m < 8) : xs[8 * k + m]?.getD 0 = xs[8 * k + m]'(by omega) := by
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hu0 : Channel.u32 xs (2 * k) =
      xs[8 * k + 3]'(by omega) ++ xs[8 * k + 2]'(by omega) ++
      xs[8 * k + 1]'(by omega) ++ xs[8 * k]'(by omega) := by
    unfold Channel.u32
    rw [show 4 * (2 * k) = 8 * k by omega,
      hget 3 (by omega), hget 2 (by omega), hget 1 (by omega),
      show xs[8 * k]?.getD 0 = xs[8 * k]'(by omega) by simpa using hget 0 (by omega)]
  have hu1 : Channel.u32 xs (2 * k + 1) =
      xs[8 * k + 7]'(by omega) ++ xs[8 * k + 6]'(by omega) ++
      xs[8 * k + 5]'(by omega) ++ xs[8 * k + 4]'(by omega) := by
    unfold Channel.u32
    rw [show 4 * (2 * k + 1) + 3 = 8 * k + 7 by omega,
      show 4 * (2 * k + 1) + 2 = 8 * k + 6 by omega,
      show 4 * (2 * k + 1) + 1 = 8 * k + 5 by omega,
      show 4 * (2 * k + 1) = 8 * k + 4 by omega,
      hget 7 (by omega), hget 6 (by omega), hget 5 (by omega), hget 4 (by omega)]
  rw [hu0, hu1, le64_u32_pair]
  apply List.ext_getElem (by simp; omega)
  intro j hj1 hj2
  simp only [List.length_cons, List.length_nil] at hj1
  interval_cases j <;> simp

theorem rootBytes_length (d : Digest) : (Entry.rootBytes d).length = 32 := by
  simp [Entry.rootBytes, Entry.le128, Entry.le64]

theorem rootBytes_seed (xs : Channel.Bytes) (hlen : xs.length = 32) :
    Entry.rootBytes (Channel.seed xs) = xs := by
  simp only [Entry.rootBytes, Channel.seed, Entry.le128, Equiv.apply_symm_apply]
  rw [le64_limb_slice xs 0 (by omega), le64_limb_slice xs 1 (by omega),
    le64_limb_slice xs 2 (by omega), le64_limb_slice xs 3 (by omega)]
  apply List.ext_getElem (by simp [hlen])
  intro j hj1 hj2
  rw [hlen] at hj2
  interval_cases j <;> simp [hlen]

private theorem u32_from_extracts (y : BitVec 32) :
    y.extractLsb' 24 8 ++ y.extractLsb' 16 8 ++ y.extractLsb' 8 8 ++ y.extractLsb' 0 8 = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  interval_cases i <;> simp

private theorem u32_pair_of_le64 (x : BitVec 64) :
    (x.extractLsb' 56 8 ++ x.extractLsb' 48 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 32 8) ++
      (x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 0 8) = x := by
  have hsplit : x.extractLsb' 32 32 ++ x.extractLsb' 0 32 = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h : i < 32
    · simp [h, hi]
    · simp [h, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
  have hex_lo (s : ℕ) (hs : s + 8 ≤ 32) :
      x.extractLsb' s 8 = (x.extractLsb' 0 32).extractLsb' s 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [decide_eq_true (show s + i < 32 by omega), Bool.true_and]
  have hex_hi (s : ℕ) (hs : s + 8 ≤ 32) :
      x.extractLsb' (32 + s) 8 = (x.extractLsb' 32 32).extractLsb' s 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [decide_eq_true (show s + i < 32 by omega), Bool.true_and, Nat.add_assoc]
  rw [hex_lo 0 (by omega), hex_lo 8 (by omega), hex_lo 16 (by omega), hex_lo 24 (by omega),
    show (32 : ℕ) = 32 + 0 from rfl,
    show (40 : ℕ) = 32 + 8 from rfl,
    show (48 : ℕ) = 32 + 16 from rfl,
    show (56 : ℕ) = 32 + 24 from rfl,
    hex_hi 0 (by omega), hex_hi 8 (by omega), hex_hi 16 (by omega), hex_hi 24 (by omega),
    u32_from_extracts, u32_from_extracts, hsplit]

theorem seed_rootBytes (d : Digest) : Channel.seed (Entry.rootBytes d) = d := by
  let w0 := (Verifier.Query.halves d.1).1
  let w1 := (Verifier.Query.halves d.1).2
  let w2 := (Verifier.Query.halves d.2).1
  let w3 := (Verifier.Query.halves d.2).2
  have hlimb_at (k : ℕ) (x : BitVec 64)
      (hslice : ∀ m < 8, (Entry.rootBytes d)[8 * k + m]? = some (x.extractLsb' (8 * m) 8)) :
      Channel.limb (Entry.rootBytes d) k = x.toFin := by
    apply Fin.ext
    change (BitVec.ofFin (Channel.limb (Entry.rootBytes d) k)).toNat = x.toNat
    rw [limb_bitvec_eq]
    have hu0 : Channel.u32 (Entry.rootBytes d) (2 * k) =
        x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 0 8 := by
      unfold Channel.u32
      rw [show 4 * (2 * k) + 3 = 8 * k + 3 by omega,
        show 4 * (2 * k) + 2 = 8 * k + 2 by omega,
        show 4 * (2 * k) + 1 = 8 * k + 1 by omega,
        show 4 * (2 * k) = 8 * k + 0 by omega,
        hslice 3 (by omega), hslice 2 (by omega), hslice 1 (by omega), hslice 0 (by omega)]
      rfl
    have hu1 : Channel.u32 (Entry.rootBytes d) (2 * k + 1) =
        x.extractLsb' 56 8 ++ x.extractLsb' 48 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 32 8 := by
      unfold Channel.u32
      rw [show 4 * (2 * k + 1) + 3 = 8 * k + 7 by omega,
        show 4 * (2 * k + 1) + 2 = 8 * k + 6 by omega,
        show 4 * (2 * k + 1) + 1 = 8 * k + 5 by omega,
        show 4 * (2 * k + 1) = 8 * k + 4 by omega,
        hslice 7 (by omega), hslice 6 (by omega), hslice 5 (by omega), hslice 4 (by omega)]
      rfl
    rw [hu0, hu1, u32_pair_of_le64]
  have hrb : Entry.rootBytes d =
      Entry.le64 (BitVec.ofFin w0) ++ Entry.le64 (BitVec.ofFin w1) ++
      Entry.le64 (BitVec.ofFin w2) ++ Entry.le64 (BitVec.ofFin w3) := by
    simp [Entry.rootBytes, Entry.le128, w0, w1, w2, w3, List.append_assoc]
  have hl0 : Channel.limb (Entry.rootBytes d) 0 = w0 := by
    refine (hlimb_at 0 (BitVec.ofFin w0) ?_).trans (by ext; rfl)
    intro m hm; rw [hrb]; interval_cases m <;> rfl
  have hl1 : Channel.limb (Entry.rootBytes d) 1 = w1 := by
    refine (hlimb_at 1 (BitVec.ofFin w1) ?_).trans (by ext; rfl)
    intro m hm; rw [hrb]; interval_cases m <;> rfl
  have hl2 : Channel.limb (Entry.rootBytes d) 2 = w2 := by
    refine (hlimb_at 2 (BitVec.ofFin w2) ?_).trans (by ext; rfl)
    intro m hm; rw [hrb]; interval_cases m <;> rfl
  have hl3 : Channel.limb (Entry.rootBytes d) 3 = w3 := by
    refine (hlimb_at 3 (BitVec.ofFin w3) ?_).trans (by ext; rfl)
    intro m hm; rw [hrb]; interval_cases m <;> rfl
  unfold Channel.seed
  rw [hl0, hl1, hl2, hl3]
  exact Prod.ext (Verifier.Query.halves.symm_apply_apply d.1)
    (Verifier.Query.halves.symm_apply_apply d.2)

theorem rootBytes_toDigest (a : Aeneas.Std.Array U8 32#usize) :
    Entry.rootBytes (toDigest a) = bytes a.val :=
  rootBytes_seed (bytes a.val) (by simp [bytes, a.property])

theorem toDigest_of_rootBytes (a : Aeneas.Std.Array U8 32#usize) (d : Digest)
    (h : bytes a.val = Entry.rootBytes d) : toDigest a = d := by
  rw [toDigest, h, seed_rootBytes]

theorem toDigest_inj {a b : Aeneas.Std.Array U8 32#usize} :
    toDigest a = toDigest b ↔ a = b := by
  constructor
  · intro h
    have hb : bytes a.val = bytes b.val := by
      rw [← rootBytes_toDigest a, h, rootBytes_toDigest b]
    apply array_ext
    exact List.map_injective_iff.mpr
      (fun _ _ hxy => UScalar.eq_of_val_eq (congrArg BitVec.toNat hxy)) hb
  · rintro rfl; rfl

private theorem u32_from_to_le_bytes (x : U32) (w : Aeneas.Std.Array U8 4#usize)
    (hw_eq : w.val = List.map (UScalar.mk (ty := .U8)) x.bv.toLEBytes) :
    (w.val[3]'(by have : w.val.length = 4 := w.property; omega)).bv ++
      (w.val[2]'(by have : w.val.length = 4 := w.property; omega)).bv ++
      (w.val[1]'(by have : w.val.length = 4 := w.property; omega)).bv ++
      (w.val[0]'(by have : w.val.length = 4 := w.property; omega)).bv = x.bv := by
  have hw_len : w.val.length = 4 := w.property
  have hw : bytes w.val = x.bv.toLEBytes := by
    simp only [hw_eq, bytes, List.map_map, Function.comp_def]
    erw [List.map_id]
  have hbyte (m : ℕ) (hm : m < 4) :
      (w.val[m]'(by omega)).bv = x.bv.extractLsb' (8 * m) 8 := by
    have hget : (bytes w.val)[m]'(by simp [bytes, hw_len]; exact hm) =
        (x.bv.toLEBytes)[m]'(by simp [BitVec.toLEBytes_length]; exact hm) := by simp [hw]
    simp only [bytes, List.getElem_map] at hget
    rw [hget]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have ht := BitVec.toLEBytes_getElem_testBit x.bv m j (by simp [BitVec.toLEBytes_length]; exact hm)
      ⟨hj, by omega⟩
    simp only [Byte.testBit, BitVec.testBit_toNat] at ht
    rw [ht, BitVec.getLsbD_extractLsb', BitVec.getLsbD_eq_getElem (by omega),
      decide_eq_true hj, Bool.true_and]
  rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega)]
  exact u32_from_extracts x.bv

theorem cv_to_bytes_eq (cv : CV) :
    cv_to_bytes cv ⦃ a => toDigest a = CompressionWords.digest cv ⦄ := by
  have hcv_len : cv.val.length = 8 := cv.property
  unfold cv_to_bytes cv_to_bytes_loop
  apply loop.spec_decr_nat
    (fun (p : Aeneas.Std.Array U8 32#usize × Usize) => 8 - p.2.val)
    (fun p => p.2.val ≤ 8 ∧
      ∀ k, k < p.2.val → ∀ hk : k < cv.val.length,
        Channel.u32 (bytes p.1.val) k = (cv.val[k]'hk).bv)
  · rintro ⟨out, i⟩ ⟨hle, hdone⟩
    dsimp only at *
    unfold cv_to_bytes_loop.body
    by_cases hlt : i < 8#usize
    · have hlt' : i.val < 8 := hlt
      rw [ite_eq_left hlt]
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk hk_cv
      subst a out3 out2 out1
      by_cases heq : k = i.val
      · subst k
        have hout_len : out.val.length = 32 := out.property
        simp only [Channel.u32, bytes, Std.Array.set_val_eq, List.getElem?_map,
          i3_post, i5_post, i7_post, i9_post]
        rw [List.getElem?_eq_getElem (by simp [hout_len]; omega),
          List.getElem?_eq_getElem (by simp [hout_len]; omega),
          List.getElem?_eq_getElem (by simp [hout_len]; omega),
          List.getElem?_eq_getElem (by simp [hout_len]; omega)]
        simp only [Option.map_some, Option.getD_some]
        rw [List.getElem_set_self,
          List.getElem_set_ne (by omega), List.getElem_set_self,
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self,
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_self]
        rw [i2_post, i4_post, i6_post, i8_post]
        rw [u32_from_to_le_bytes i1 w w_post, i1_post]
      · have hkeep (m : ℕ) (hm : m < 4) :
            (bytes (((((out.set i3 i2).set i5 i4).set i7 i6).set i9 i8).val))[4 * k + m]? =
              (bytes out.val)[4 * k + m]? := by
          simp only [bytes, Std.Array.set_val_eq, List.getElem?_map,
            i3_post, i5_post, i7_post, i9_post]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        have hkeep0 :
            (bytes (((((out.set i3 i2).set i5 i4).set i7 i6).set i9 i8).val))[4 * k]? =
              (bytes out.val)[4 * k]? := by simpa using hkeep 0 (by omega)
        unfold Channel.u32
        rw [hkeep 3 (by omega), hkeep 2 (by omega), hkeep 1 (by omega), hkeep0]
        exact hdone k (by omega) hk_cv
    · rw [ite_eq_right hlt]
      have heq : i.val = 8 := by scalar_tac
      apply (WP.spec_ok _).mpr
      dsimp only
      have hlimbs (j : ℕ) (hj : j < 4) :
          Channel.limb (bytes out.val) j = cvLimb cv ⟨j, hj⟩ := by
        unfold Channel.limb cvLimb CompressionWords.pair
        congr 1
        rw [hdone (2 * j) (by omega) (by omega),
          hdone (2 * j + 1) (by omega) (by omega)]
        rfl
      unfold toDigest Channel.seed CompressionWords.digest
      rw [hlimbs 0 (by omega), hlimbs 1 (by omega), hlimbs 2 (by omega), hlimbs 3 (by omega)]
      rfl
  · exact ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩

private theorem halves_symm_eq (a b : Verifier.Query.Limb) (w : BitVec 128)
    (hlo : w.toNat % 2 ^ 64 = a.val) (hhi : w.toNat / 2 ^ 64 = b.val) :
    Verifier.Query.halves.symm (a, b) = w := by
  apply Verifier.Query.halves.injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (Fin.ext hlo.symm) (Fin.ext hhi.symm)

theorem digest_iv_eq : CompressionWords.digest compression.IV = Commitment.LaneCodec.iv := by
  unfold CompressionWords.digest Commitment.LaneCodec.iv
  refine Prod.ext (halves_symm_eq _ _ _ ?_ ?_) (halves_symm_eq _ _ _ ?_ ?_)
  all_goals
    simp only [cvLimb, CompressionWords.pair, compression.IV, Array.make_val]
    decide

theorem digest_eq_spec (a b : Aeneas.Std.Array U8 32#usize) :
    digest_eq a b ⦃ eq => eq = decide (toDigest a = toDigest b) ⦄ := by
  have ha_len : a.val.length = 32 := a.property
  have hb_len : b.val.length = 32 := b.property
  simp only [decide_eq_decide.mpr toDigest_inj]
  unfold digest_eq digest_eq_loop
  apply loop.spec_decr_nat
    (fun (i : Usize) => 32 - i.val)
    (fun i => i.val ≤ 32 ∧
      ∀ k, k < i.val → ∀ hka : k < a.val.length, ∀ hkb : k < b.val.length,
        a.val[k]'hka = b.val[k]'hkb)
  · intro i ⟨hle, hdone⟩
    unfold digest_eq_loop.body
    by_cases hlt : i < 32#usize
    · have hlt' : i.val < 32 := hlt
      rw [ite_eq_left hlt]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      by_cases hne : x != y
      · rw [ite_eq_left hne]
        apply (WP.spec_ok _).mpr
        have hxy : x ≠ y := by simpa [bne_iff_ne] using hne
        have hab : a ≠ b := fun h => hxy (by subst h; rw [hx, hy])
        exact (decide_eq_false hab).symm
      · rw [ite_eq_right hne]
        have hxy : x = y := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
        step as ⟨i3, hi3⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro k hk hka hkb
        by_cases heq : k = i.val
        · subst k; rw [← hx, ← hy, hxy]
        · exact hdone k (by omega) hka hkb
    · rw [ite_eq_right hlt]
      have heq : i.val = 32 := by scalar_tac
      apply (WP.spec_ok _).mpr
      have hab : a = b := by
        apply array_ext
        apply List.ext_getElem (by rw [ha_len, hb_len])
        intro k hk1 hk2
        exact hdone k (by omega) hk1 hk2
      exact (decide_eq_true hab).symm
  · exact ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩

private theorem parent_loop_eq (left right : Aeneas.Std.Array U8 32#usize) :
    hash_parent_with_loop left right (Array.repeat 16#usize 0#u32) 0#usize ⦃ m1 =>
      readBlock m1 = (toDigest left, toDigest right) ⦄ := by
  have hl_len : left.val.length = 32 := left.property
  have hr_len : right.val.length = 32 := right.property
  unfold hash_parent_with_loop
  apply loop.spec_decr_nat
    (fun (p : Buffer × Usize) => 8 - p.2.val)
    (fun p => p.2.val ≤ 8 ∧
      ∀ k, k < p.2.val → ∀ (hk0 : k < p.1.val.length) (hk8 : 8 + k < p.1.val.length),
        (p.1.val[k]'hk0).bv = Channel.u32 (bytes left.val) k ∧
        (p.1.val[8 + k]'hk8).bv = Channel.u32 (bytes right.val) k)
  · rintro ⟨m, i⟩ ⟨hle, hdone⟩
    dsimp only at *
    unfold hash_parent_with_loop.body
    by_cases hlt : i < 8#usize
    · have hlt' : i.val < 8 := hlt
      rw [ite_eq_left hlt]
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk hk0 hk8
      subst a m1
      have hfrom (b0 b1 b2 b3 : U8) (hp) :
          BitVec.cast hp (BitVec.fromLEBytes (List.map U8.bv (Array.make 4#usize [b0, b1, b2, b3]).val)) =
            b3.bv ++ b2.bv ++ b1.bv ++ b0.bv := by
        change BitVec.cast (by rfl : 8 * 4 = 32) (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv]) = _
        simp [BitVec.fromLEBytes]
        apply BitVec.eq_of_getLsbD_eq
        intro idx hidx
        rw [BitVec.getLsbD_append (x := b3.bv ++ b2.bv ++ b1.bv) (y := b0.bv)]
        simp only [BitVec.getLsbD_append]
        interval_cases idx <;> simp
      by_cases heq : k = i.val
      · subst k
        simp only [Std.Array.set_val_eq, List.getElem_set, i14_post, ↓reduceIte]
        repeat rw [ite_eq_right (by omega)]
        rw [i8_post, i13_post, hfrom, hfrom]
        simp only [Channel.u32, bytes, List.getElem?_map,
          i1_post, i3_post, i5_post, i7_post, i9_post, i10_post, i11_post, i12_post,
          j_post, i2_post, i4_post, i6_post]
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)]
        simp
      · have hm_len : m.val.length = 16 := m.property
        simp only [Std.Array.set_val_eq, List.getElem_set, i14_post]
        repeat rw [ite_eq_right (by omega)]
        exact hdone k (by omega) (by omega) (by omega)
    · rw [ite_eq_right hlt]
      have heq : i.val = 8 := by scalar_tac
      apply (WP.spec_ok _).mpr
      have hm_len : m.val.length = 16 := m.property
      apply Verifier.Query.eight.injective
      rw [readBlock, Equiv.apply_symm_apply]
      have hlimb_l (j : ℕ) (hj : j < 4) :
          Fin.ofNat (2 ^ 64) (CompressionWords.pair (m.val[2 * j]'(by omega))
            (m.val[2 * j + 1]'(by omega))) =
            Channel.limb (bytes left.val) j := by
        unfold Channel.limb CompressionWords.pair
        congr 1
        change (m.val[2 * j]'(by omega)).bv.toNat |||
          ((m.val[2 * j + 1]'(by omega)).bv.toNat <<< 32) = _
        rw [(hdone (2 * j) (by omega) (by omega) (by omega)).1,
          (hdone (2 * j + 1) (by omega) (by omega) (by omega)).1]
      have hlimb_r (j : ℕ) (hj : j < 4) :
          Fin.ofNat (2 ^ 64) (CompressionWords.pair (m.val[8 + 2 * j]'(by omega))
            (m.val[8 + (2 * j + 1)]'(by omega))) =
            Channel.limb (bytes right.val) j := by
        unfold Channel.limb CompressionWords.pair
        congr 1
        change (m.val[8 + 2 * j]'(by omega)).bv.toNat |||
          ((m.val[8 + (2 * j + 1)]'(by omega)).bv.toNat <<< 32) = _
        rw [(hdone (2 * j) (by omega) (by omega) (by omega)).2,
          (hdone (2 * j + 1) (by omega) (by omega) (by omega)).2]
      funext idx
      fin_cases idx <;>
        (unfold Verifier.Query.eight toDigest Channel.seed
         dsimp only [Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
         simp only [Equiv.apply_symm_apply]
         first
         | exact hlimb_l 0 (by omega)
         | exact hlimb_l 1 (by omega)
         | exact hlimb_l 2 (by omega)
         | exact hlimb_l 3 (by omega)
         | (show Fin.ofNat (2 ^ 64) (CompressionWords.pair (m.val[8 + 0]'(by omega)) (m.val[8 + 1]'(by omega))) = _
            exact hlimb_r 0 (by omega))
         | (show Fin.ofNat (2 ^ 64) (CompressionWords.pair (m.val[8 + 2]'(by omega)) (m.val[8 + 3]'(by omega))) = _
            exact hlimb_r 1 (by omega))
         | (show Fin.ofNat (2 ^ 64) (CompressionWords.pair (m.val[8 + 4]'(by omega)) (m.val[8 + 5]'(by omega))) = _
            exact hlimb_r 2 (by omega))
         | (show Fin.ofNat (2 ^ 64) (CompressionWords.pair (m.val[8 + 6]'(by omega)) (m.val[8 + 7]'(by omega))) = _
            exact hlimb_r 3 (by omega)))
  · exact ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩

theorem hash_parent_with_eq {A : Type} (fmt : Commitment.Layout A)
    (hiv : fmt.iv = Commitment.LaneCodec.iv) (f : Channel.Table)
    (left right : Aeneas.Std.Array U8 32#usize) (prior : List Key) :
    hash_parent_with (Framing.keyOracle f) prior left right ⦃ out =>
      toDigest out.1 = Tree.hash fmt f (toDigest left) (toDigest right) ∧
      out.2 = prior ++ [(fmt.iv,(toDigest left,toDigest right),0,64,4)] ⦄ := by
  unfold hash_parent_with
  apply WP.spec_bind (parent_loop_eq left right)
  intro m1 hm1
  have hpar : PARENT = ok 4#u32 := by unfold PARENT; rfl
  rw [hpar,bind_ok]
  have id : Framing.rawKey (compression.IV,m1,0#u64,64#u32,4#u32) =
      (fmt.iv,(toDigest left,toDigest right),0,64,4) := by
    unfold Framing.rawKey
    rw [digest_iv_eq,hiv,hm1]
    rfl
  simp only [Framing.keyOracle,id,bind_ok]
  apply WP.spec_bind (cv_to_bytes_eq _)
  intro a ha
  apply (WP.spec_ok _).mpr
  exact ⟨ha.trans (Framing.digest_first _),rfl⟩

end Ironwood.Verifier.Rust.OuterMerkle
