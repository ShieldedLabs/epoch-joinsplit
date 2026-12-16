import Rust.Leaf.Funs
import Boundary.FieldStream
import Mathlib.Tactic.IntervalCases
import Ironwood.Verifier.Query

namespace Ironwood.Verifier.Rust.Positions
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript epoch_joinsplit.transcript.cursor
open Ironwood.Verifier.Query
set_option maxHeartbeats 1200000
abbrev Buffer := Aeneas.Std.Array U32 16#usize
abbrev CV := Aeneas.Std.Array U32 8#usize
abbrev Xof (C : Type) := core.ops.function.FnMut C (CV × Buffer × U64 × U32 × U32) Buffer

structure Source (C : Type) where
  raw : Xof C
  input : Input

variable {C : Type} (source : Source C) (state : ℕ → C)

def pair (lo hi : U32) := lo.val ||| (hi.val <<< 32)
def Matches (w : Buffer) (z : Stream) : Prop :=
  ∀ j : Fin 8, pair (w.val[2*j.val]'(by scalar_tac)) (w.val[2*j.val+1]'(by scalar_tac)) =
    (eight z j).val

def Provides (z : Replies) := ∀ i : U64, ∀ h : i.val < 9,
  Input.squeeze source.raw source.input i (state i.val) ⦃ w => Matches w.1 (z ⟨i.val,h⟩) ∧ w.2 = state (i.val+1) ⦄

-- Little-endian representation of an arbitrary compression reply. This
-- interpretation contains no work test, masking or position selection.
def encode (s : Stream) : Buffer :=
  Array.make 16#usize (List.ofFn fun i : Fin 16 =>
    let x := eight s ⟨i.val/2,by omega⟩
    U32.ofNatCore (if i.val % 2 = 0 then x.val % 2^32 else x.val / 2^32)
      (by change _ < 2^32; split <;> omega))

theorem encoded (s : Stream) : Matches (encode s) s := by
  intro j
  simp only [encode,Array.make_val,List.getElem_ofFn]
  simp only [show 2*j.val/2 = j.val by omega,show (2*j.val+1)/2 = j.val by omega,
    show (2*j.val)%2 = 0 by omega,show (2*j.val+1)%2 ≠ 0 by omega,ite_true,ite_false]
  simp only [pair,U32.ofNatCore_val_eq,Fin.eta]
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0 < 2^32)),
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

private theorem shifted (hi : U32) :
    (UScalar.cast .U64 hi).val <<< 32 % U64.size = hi.val <<< 32 := by
  have bound : hi.val < 2^32 := hi.bv.isLt
  rw [U32.cast_U64_val_eq,show U64.size = 2^64 by scalar_tac,
    Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

private theorem leading (bits : U32) (pos : 0 < bits.val) (le : bits.val ≤ 64) (x : U64) :
    core.num.U64.leading_zeros x ≥ bits ↔ x.val < 2^(64-bits.val) := by
  change (core.num.U64.leading_zeros x).val ≥ bits.val ↔ x.bv.toNat < 2^(64-bits.val)
  change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros x.bv)).toNat ≥ bits.val ↔ _
  rw [BitVec.toNat_ofNat,Aeneas.Std.BitVec.leadingZeros]
  split
  · rename_i h; simp [h,le]
  · rename_i h
    have nz : x.bv.toNat ≠ 0 := by
      intro e
      exact h (BitVec.eq_of_toNat_eq e)
    rw [← Nat.log_lt_iff_lt_pow (by decide) nz,Nat.mod_eq_of_lt (by omega)]
    omega

theorem powTag (lo hi bits : U32) (le : bits.val ≤ 64) :
    check_pow_words lo hi bits ⦃ b => b = true ↔ pair lo hi < 2^(64-bits.val) ⦄ := by
  unfold check_pow_words
  split
  · rename_i h
    subst bits
    simp only [spec_ok,true_iff]
    have l : lo.val < 2^32 := lo.bv.isLt
    have h : hi.val < 2^32 := hi.bv.isLt
    change pair lo hi < 2^64
    rw [pair,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt l,Nat.shiftLeft_eq]
    omega
  rename_i nz
  have pos : 0 < bits.val := by scalar_tac
  step*
  rw [decide_eq_true_eq,i3_post,leading bits pos le,tag_post,UScalar.val_or,i1_post,i_post,shifted,
    i2_post,U32.cast_U64_val_eq,Nat.or_comm]
  rfl

def Chaining (w : CV) (z : Stream) :=
  ∃ buf, Matches buf z ∧ w.val = buf.val.take 8

def cvLimb (cv : CV) (j : Fin 4) : Limb :=
  Fin.ofNat _ (pair (cv.val[2*j.val]'(by scalar_tac)) (cv.val[2*j.val+1]'(by scalar_tac)))

def digest (cv : CV) : DriftLab.FiatShamir.Blake3.Digest :=
  (halves.symm (cvLimb cv 0,cvLimb cv 1), halves.symm (cvLimb cv 2,cvLimb cv 3))

theorem cv_eq {cv : CV} {s : Stream} (h : Chaining cv s) : digest cv = s.1 := by
  obtain ⟨w,hw,take⟩ := h
  have limb (j : Fin 4) : cvLimb cv j = eight s ⟨j.val,by omega⟩ := by
    apply Fin.ext
    simp only [cvLimb,take,List.getElem_take,Fin.val_ofNat]
    rw [hw ⟨j.val,by omega⟩,Nat.mod_eq_of_lt (Fin.isLt _)]
  unfold digest
  rw [limb,limb,limb,limb]
  change (halves.symm (halves s.1.1),halves.symm (halves s.1.2)) = s.1
  simp

open Ironwood.Boundary.FieldStream (Batch front atHead atTail)
open Ironwood.Boundary

def HasBatch {m : ℕ} (z : Batch m) := ∀ i : U64, ∀ h : i.val < m+1,
  Input.squeeze source.raw source.input i (state i.val) ⦃ w => Matches w.1 (z ⟨i.val,h⟩) ∧ w.2 = state (i.val+1) ⦄

def Offset {m : ℕ} (w : Bool) (z : Batch m) (n : ℕ) (c : Cursor) :=
  ∃ j : Fin (m+1), Matches c.words (z j) ∧ c.next_counter.val = j.val+1 ∧
    c.pos.val ≤ c.end.val ∧
    ((j.val = 0 ∧ c.pos.val = 8+2*n ∧ c.end.val = 8+2*front w) ∨
     (j.val > 0 ∧ 2*n+16 = 16*j.val+c.pos.val+2*front w ∧ c.end.val = 16))

abbrev Aligned (z : Replies) (n : ℕ) (c : Cursor) := Offset true (m := 8) z n c

-- The refill branch has a transient offset of zero. It always reads
-- a limb before returning control to the caller.
def Active (z : Replies) (n : ℕ) (c : Cursor) := Aligned z n c ∧ 0 < c.pos.val

theorem counters {z : Replies} {n : ℕ} {c : Cursor} (h : Active z n c) :
    c.next_counter.val = 1 + (n+4)/8 ∧ c.next_counter.val ≤ 9 := by
  obtain ⟨⟨j,_,hc,le,e⟩,pos⟩ := h
  simp [front] at e
  omega

theorem startBatch {m : ℕ} (z : Batch m) (valid : HasBatch source state z)
    (bits : U32) (le : bits.val ≤ 64) :
    Cursor.start source.raw bits source.input (state 0) ⦃ o => o.2 = state 1 ∧ match o.1 with
      | none => ¬ (eight (z 0) 7).val < 2^(64-bits.val)
      | some (cv,c) => (eight (z 0) 7).val < 2^(64-bits.val) ∧ Chaining cv (z 0) ∧
          Offset (decide (bits > 0#u32)) z 0 c ∧ 0 < c.pos.val ⦄ := by
  unfold Cursor.start
  have first := valid 0#u64 (by simp)
  simp only [show (0#u64).val = 0 by rfl] at first
  step with first
  step
  step
  step with powTag i i1 bits le
  have test : b = true ↔ (eight (z 0) 7).val < 2^(64-bits.val) := by
    rw [b_post,i_post,i1_post]
    exact iff_of_eq (congrArg (· < 2^(64-bits.val)) (w_post 7))
  cases hb : b
  · simp only [Bool.false_eq_true,ite_false,spec_ok]
    refine ⟨squeeze1_post,?_⟩
    exact mt test.mpr (by simp [hb])
  · simp only [ite_true]
    iterate 8 step
    have copy : Chaining (Array.make 8#usize [i2,i3,i4,i5,i6,i7,i8,i9]) (z 0) := by
      refine ⟨w,w_post,?_⟩
      simp only [Array.make,i2_post,i3_post,i4_post,i5_post,i6_post,i7_post,i8_post,i9_post]
      have h : w.val.length = 16 := by scalar_tac
      apply List.ext_getElem
      · simp [h]
      intro i lt _
      change i < 8 at lt
      rw [List.getElem_take]
      interval_cases i <;> rfl
    split
    · rename_i h
      simp only [decide_eq_true h,spec_ok]
      exact ⟨squeeze1_post,test.mp hb,copy,⟨0,w_post,rfl,by dsimp; decide,Or.inl ⟨rfl,rfl,rfl⟩⟩,by decide⟩
    · rename_i h
      simp only [decide_eq_false h,spec_ok]
      exact ⟨squeeze1_post,test.mp hb,copy,⟨0,w_post,rfl,by dsimp; decide,Or.inl ⟨rfl,rfl,rfl⟩⟩,by decide⟩

theorem beginStream (z : Replies) (valid : Provides source state z) :
    Cursor.start source.raw 18#u32 source.input (state 0) ⦃ o => o.2 = state 1 ∧ match o.1 with
      | none => tag z ≠ 0
      | some (cv,c) => tag z = 0 ∧ Chaining cv (z 0) ∧ Active z 0 c ⦄ := by
  apply WP.spec_mono (startBatch source state (m := 8) z valid 18#u32 (by decide))
  rintro ⟨_|⟨cv,c⟩,s⟩ h <;> simp only [ne_eq,work] <;> exact h

theorem readBatch {m : ℕ} (w : Bool) (z : Batch m) (valid : HasBatch source state z)
    (small : m+1 < 2^64) (i : Fin (front w + m*8)) (c : Cursor) (atIndex : Offset w z i.val c) :
    Cursor.read source.raw c source.input (state c.next_counter.val) ⦃ r =>
      r.1.val = (FieldStream.tape w z i).val ∧ (Offset w z (i.val+1) r.2.1 ∧ 0 < r.2.1.pos.val) ∧ r.2.2 = state r.2.1.next_counter.val ⦄ := by
  have size : front w ≤ 4 := by cases w <;> decide
  unfold Cursor.read
  apply WP.spec_bind (Pₘ := fun p =>
    Offset w z i.val ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1⟩ ∧ p.2.1.val < p.2.2.1.val ∧
    p.2.2.2.2 = state p.2.2.2.1.val)
  · obtain ⟨j,hw,counter,le,align⟩ := atIndex
    split
    · rename_i eq
      rw [eq] at align
      step with valid c.next_counter (by omega)
      step
      refine ⟨⟨_,‹Matches _ _›,?_,?_,Or.inr ⟨?_,?_,?_⟩⟩,?_,?_⟩
      all_goals simp [squeeze2_post,i3_post]
      all_goals omega
    · rename_i ne
      have lt : c.pos.val < c.end.val := lt_of_le_of_ne le (ne ∘ UScalar.eq_of_val_eq)
      exact (WP.spec_ok _).mpr ⟨⟨j,hw,counter,le,align⟩,lt,rfl⟩
  · rintro ⟨buf,p,e,next,src⟩ ⟨⟨j,matchBuf,counter,le,align⟩,lt,srcEq⟩
    dsimp only at matchBuf counter le align lt
    have bound : p.val + 2 ≤ 16 := by omega
    step*
    constructor
    · let l : Fin 8 := ⟨p.val / 2, by omega⟩
      have atLimb : FieldStream.tape w z i = eight (z j) l := by
        rcases align with h|h
        · let a : Fin (front w) := ⟨i.val,by omega⟩
          refine (atHead w z a).trans ?_
          rw [show j = 0 by ext; exact h.1]
          apply congrArg (eight (z 0))
          ext
          dsimp [a,l]
          omega
        · let a : Fin (m*8) := ⟨i.val-front w,by omega⟩
          have back : i = ⟨front w+a.val,by dsimp [a];omega⟩ := by ext; dsimp [a]; omega
          rw [back,atTail]
          have eq : (⟨a.val/8+1,by omega⟩ : Fin (m+1)) = j := by ext; dsimp [a]; omega
          rw [eq]
          apply congrArg (eight (z j))
          ext
          dsimp [a,l]
          omega
      rw [atLimb,← matchBuf l,i8_post,UScalar.val_or,i5_post,U32.cast_U64_val_eq,i7_post,
        i6_post,shifted,lo_post,hi_post]
      have pos : 2*l.val = p.val := by dsimp [l]; omega
      simp only [pair,pos,i3_post]
    · refine ⟨⟨j,matchBuf,counter,?_,?_⟩,?_,srcEq⟩ <;> (try dsimp only) <;> omega

theorem readWord (z : Replies) (valid : Provides source state z)
    (i : Fin 64) (c : Cursor) (atIndex : Aligned z i.val c) :
    Cursor.read source.raw c source.input (state c.next_counter.val) ⦃ r =>
      r.1.val = (words z i).val ∧ Active z (i.val+1) r.2.1 ∧ r.2.2 = state r.2.1.next_counter.val ⦄ :=
  readBatch source state true (m := 8) z valid (by decide)
    ⟨i.val,by change i.val < 67; omega⟩ c atIndex

variable {b : ℕ}

private theorem fits (small : b < 32) : b < UScalarTy.Usize.numBits := by
  change b < System.Platform.numBits
  rcases System.Platform.numBits_eq with e|e <;> omega

def index (small : b < 32) : Fin (2^b) ↪ Usize where
  toFun x := Usize.ofNatCore x.val (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (fits small).le))
  inj' := by
    intro x y h
    apply Fin.ext
    exact congrArg (fun x : Usize => x.val) h

theorem position (small : b < 32) (z : Replies) (valid : Provides source state z) (i : Fin 64)
    (c : Cursor) (atIndex : Aligned z i.val c) (mask : Usize) (hm : mask.val = 2^b-1) :
    Cursor.position source.raw c mask source.input (state c.next_counter.val) ⦃ r =>
      r.1 = index small (tape (by omega : b ≤ 64) z i) ∧ Active z (i.val+1) r.2.1 ∧ r.2.2 = state r.2.1.next_counter.val ⦄ := by
  unfold Cursor.position
  step with readWord source state z valid i c atIndex
  step*
  refine ⟨UScalar.eq_of_val_eq ?_,i_post1,squeeze1_post⟩
  rw [i2_post,UScalar.val_and,i1_post,UScalar.cast_val_eq,hm,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (fits small).le),i_post]
  rfl

end Ironwood.Verifier.Rust.Positions

namespace Ironwood.Verifier.Rust.Framing
open Aeneas Aeneas.Std epoch_joinsplit.transcript.cursor
open Ironwood.Verifier.Rust.Positions
open Ironwood.Security (Key)
def readBlock (w : Buffer) := Query.eight.symm fun j =>
  Fin.ofNat _ (pair (w.val[2*j.val]'(by scalar_tac)) (w.val[2*j.val+1]'(by scalar_tac)))

abbrev Arguments := CV × Buffer × U64 × U32 × U32

def rawKey (a : Arguments) : Key :=
  (digest a.1, readBlock a.2.1, a.2.2.1.bv, a.2.2.2.1.bv, a.2.2.2.2.bv)

def first (z : Query.Stream) : CV := Array.make 8#usize ((encode z).val.take 8) (by scalar_tac)

theorem digest_first (z : Query.Stream) : digest (first z) = z.1 :=
  cv_eq ⟨encode z,encoded z,rfl⟩


theorem read_encode (s : Query.Stream) : readBlock (encode s) = s := by
  apply Query.eight.injective
  rw [readBlock,Equiv.apply_symm_apply]
  funext j
  apply Fin.ext
  simp only [Fin.ofNat,encoded s j,Nat.mod_eq_of_lt (Fin.isLt _)]

theorem flags : epoch_joinsplit.transcript.FLAGS_FS_SQUEEZE = .ok 24#u32 := by
  unfold epoch_joinsplit.transcript.FLAGS_FS_SQUEEZE epoch_joinsplit.transcript.ROOT
    epoch_joinsplit.transcript.KEYED_HASH
  rw [show (1#u32 <<< 4#i32 : Result U32) = .ok 16#u32 by rfl,
    show (1#u32 <<< 3#i32 : Result U32) = .ok 8#u32 by rfl]
  simp
  rfl

end Ironwood.Verifier.Rust.Framing
