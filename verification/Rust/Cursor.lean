import Rust.Absorption

/-! One BLAKE3 XOF family. Counter zero contributes the CV and either
three or four output limbs. Every refill uses the original CV and block. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Cursor
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript epoch_joinsplit.transcript.cursor
open Ironwood.Boundary FieldStream Ironwood.Verifier.Query CompressionWords
open Framing (keyOracle readBlock)
set_option maxHeartbeats 1150000
set_option maxRecDepth 5000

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

theorem flags : epoch_joinsplit.transcript.FLAGS_FS_SQUEEZE = .ok 24#u32 := by
  unfold epoch_joinsplit.transcript.FLAGS_FS_SQUEEZE epoch_joinsplit.transcript.ROOT
    epoch_joinsplit.transcript.KEYED_HASH
  rw [show (1#u32 <<< 4#i32 : Result U32) = .ok 16#u32 by rfl,
    show (1#u32 <<< 3#i32 : Result U32) = .ok 8#u32 by rfl]
  simp
  rfl

def family (cv : CV) (b : Buffer) : Block := (digest cv, readBlock b)

def trace (l : List Security.Key) (b : Block) (n : ℕ) :=
  l ++ (List.range n).map (key b)

variable (f : Channel.Table)

theorem squeeze (cv : CV) (b : Buffer) (n : U64) (l : List Security.Key) :
    let q := family cv b
    (keyOracle f).compress_xof (trace l q n.val) cv b n 64#u32 24#u32 ⦃ r =>
      Matches r.1 (f (key q n.val)) ∧ r.2 = trace l q (n.val+1) ⦄ := by
  intro q
  have eq : Framing.rawKey (cv,b,n,64#u32,24#u32) = key q n.val := by
    simp only [Framing.rawKey,key,q,family]
    rw [show BitVec.ofNat 64 n.val = n.bv by apply BitVec.eq_of_toNat_eq; exact Nat.mod_eq_of_lt n.bv.isLt]
    rfl
  simp only [keyOracle,eq,spec_ok,trace,List.range_succ,List.map_append,
    List.append_assoc,List.map_cons,List.map_nil]
  exact ⟨encoded _,trivial⟩

def Offset (w : Bool) {m : ℕ} (z : Batch m) (n : ℕ) (c : XofCursor) :=
  ∃ j : Fin (m+1), Matches c.words (z j) ∧ c.next_counter.val = j.val+1 ∧
    c.pos.val ≤ c.end.val ∧
    ((j.val = 0 ∧ c.pos.val = 8+2*n ∧ c.end.val = 8+2*front w) ∨
     (j.val > 0 ∧ 2*n+16 = 16*j.val+c.pos.val+2*front w ∧ c.end.val = 16))

theorem start (cv : CV) (b : Buffer) (bits : U32) (le : bits.val ≤ 64)
    (l : List Security.Key) (m : ℕ) :
    let q := family cv b
    let z := stream f q m
    XofCursor.start (keyOracle f) cv b bits l ⦃ o =>
      o.2 = trace l q 1 ∧ match o.1 with
        | none => ¬ (eight (z 0) 7).val < 2^(64-bits.val)
        | some c => (eight (z 0) 7).val < 2^(64-bits.val) ∧ digest c.next_cv = (z 0).1 ∧
          0 < c.pos.val ∧ family c.cv c.block = q ∧ Offset (decide (bits > 0#u32)) z 0 c ⦄ := by
  intro q z
  unfold XofCursor.start
  rw [flags]
  apply WP.spec_bind (show ok 24#u32 ⦃ i => i = 24#u32 ⦄ from (WP.spec_ok _).mpr rfl)
  rintro _ rfl
  have h := squeeze f cv b 0#u64 l
  simp only [show (0#u64).val = 0 by rfl,trace,List.range_zero,List.map_nil,List.append_nil] at h
  apply WP.spec_bind h
  rintro ⟨w,cs⟩ ⟨hw,hc⟩
  dsimp only at hw hc
  have matchW : Matches w (z 0) := hw
  step as ⟨i1,i1_post⟩
  step as ⟨i2,i2_post⟩
  step with powTag i1 i2 bits le as ⟨b1,b1_post⟩
  have test : b1 = true ↔ (eight (z 0) 7).val < 2^(64-bits.val) := by
    rw [b1_post,i1_post,i2_post]
    exact iff_of_eq (congrArg (· < 2^(64-bits.val)) (matchW 7))
  cases hb : b1
  · simp only [Bool.false_eq_true,ite_false,spec_ok]
    exact ⟨hc,mt test.mpr (by simp [hb])⟩
  · simp only [ite_true]
    step
    step
    cases r with
    | Err _ =>
      have len : s.length = 8 := by simp [s_post]
      exact False.elim (r_post len)
    | Ok a =>
      have copy : Chaining a (z 0) := by
        refine ⟨w,matchW,?_⟩
        rw [r_post.1,s_post]
        simp [List.slice]
      simp only [core.result.Result.unwrap]
      apply WP.spec_bind (show ok a ⦃ x => x = a ⦄ from (WP.spec_ok _).mpr rfl)
      rintro _ rfl
      split
      · rename_i h
        simp only [decide_eq_true h,spec_ok]
        exact ⟨hc,test.mp hb,cv_eq copy,by decide,rfl,0,matchW,rfl,by dsimp; decide,Or.inl ⟨rfl,rfl,rfl⟩⟩
      · rename_i h
        simp only [decide_eq_false h,spec_ok]
        exact ⟨hc,test.mp hb,cv_eq copy,by decide,rfl,0,matchW,rfl,by dsimp; decide,Or.inl ⟨rfl,rfl,rfl⟩⟩


theorem read {m : ℕ} (w : Bool) (small : m+1 < 2^64) (i : Fin (front w + m*8))
    (c : XofCursor) (l : List Security.Key) :
    let q := family c.cv c.block
    let z := stream f q m
    Offset w z i.val c →
    XofCursor.read (keyOracle f) c (trace l q c.next_counter.val) ⦃ r =>
      r.1.val = (FieldStream.tape w z i).val ∧ Offset w z (i.val+1) r.2.1 ∧
      0 < r.2.1.pos.val ∧ family r.2.1.cv r.2.1.block = q ∧ r.2.1.next_cv = c.next_cv ∧
      r.2.2 = trace l q r.2.1.next_counter.val ⦄ := by
  intro q z atIndex
  have size : front w ≤ 4 := by cases w <;> decide
  unfold XofCursor.read
  apply WP.spec_bind (Pₘ := fun p =>
    Offset w z i.val ⟨c.cv,c.block,c.next_cv,p.1,p.2.1,p.2.2.1,p.2.2.2.1⟩ ∧ p.2.1.val < p.2.2.1.val ∧
    p.2.2.2.2 = trace l q p.2.2.2.1.val)
  · obtain ⟨j,hw,counter,le,align⟩ := atIndex
    split
    · rename_i eq
      rw [eq] at align
      rw [flags]
      apply WP.spec_bind (show ok 24#u32 ⦃ i => i = 24#u32 ⦄ from (WP.spec_ok _).mpr rfl)
      rintro _ rfl
      apply WP.spec_bind (squeeze f c.cv c.block c.next_counter l)
      rintro ⟨a,cs⟩ ⟨ha,hcs⟩
      dsimp only at ha hcs
      have count : c.next_counter.val + 1 ≤ U64.max := by
        rw [U64.max_eq]
        omega
      step as ⟨next,inc⟩
      refine ⟨⟨⟨c.next_counter.val,by omega⟩,ha,inc,by dsimp; decide,Or.inr ⟨?_,?_,rfl⟩⟩,by decide,?_⟩
      · dsimp only; omega
      · dsimp only; simp; omega
      · rw [inc]; exact hcs
    · rename_i ne
      have lt : c.pos.val < c.end.val := lt_of_le_of_ne le (ne ∘ UScalar.eq_of_val_eq)
      exact (WP.spec_ok _).mpr ⟨⟨j,hw,counter,le,align⟩,lt,rfl⟩
  · rintro ⟨buf,p,e,next,src⟩ ⟨⟨j,matchBuf,counter,le,align⟩,lt,srcEq⟩
    dsimp only at matchBuf counter le align lt
    have bound : p.val + 2 ≤ 16 := by omega
    step*
    have cast (x : U32) : core.convert.num.FromU64U32.from x = UScalar.cast .U64 x := rfl
    simp only [cast]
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
    · refine ⟨⟨j,matchBuf,counter,?_,?_⟩,?_,rfl,srcEq⟩ <;> (try dsimp only) <;> omega

end Ironwood.Verifier.Rust.Cursor
