import Spec.RecoveryJoinSplit
import Mathlib.Data.Fin.Basic

namespace RecoveryJoinSplit.Statement
open HashBased

private def halves (n m : Nat) (v : Bytes (n+m)) : Bytes n × Bytes m :=
  (Vector.ofFn (fun i => v[i.val]'(by omega)), Vector.ofFn (fun i => v[n+i.val]'(by omega)))

private theorem halves_append (a : Bytes n) (b : Bytes m) : halves n m (a ++ b) = (a,b) := by
  apply Prod.ext <;> apply Vector.ext <;> intro i hi
  all_goals simp [halves]

private theorem append_halves (v : Bytes (n+m)) : (halves n m v).1 ++ (halves n m v).2 = v := by
  apply Vector.ext
  intro i hi
  by_cases h : i < n
  · rw [Vector.getElem_append_left h]
    simp [halves]
  · rw [Vector.getElem_append_right hi (by omega)]
    simp [halves,show n+(i-n) = i by omega]

private def magnitude (bs : List UInt8) : Nat :=
  bs.foldr (fun b n => b.toNat + 256*n) 0

private theorem littleNat_list (v : Bytes n) : littleNat v.toArray = magnitude v.toList := by
  simp only [littleNat,magnitude,Vector.toList,Array.foldr_toList]

private theorem digitExpansion (bs : List UInt8) :
    (le bs.length (magnitude bs)).toList = bs := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    simp only [le,Vector.toList_ofFn,List.length_cons,List.ofFn_succ,Fin.val_zero,
      Nat.mul_zero,Nat.shiftRight_zero,Fin.val_succ] at ⊢
    have magnitude_cons : magnitude (b::tail) = b.toNat + 256*magnitude tail := rfl
    rw [magnitude_cons]
    congr 1
    · apply UInt8.toNat_inj.mp
      change (b.toNat + 256*magnitude tail)%256 = b.toNat
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.toNat_lt]
    · apply Eq.trans _ ih
      rw [le,Vector.toList_ofFn]
      apply congrArg List.ofFn
      funext j
      rw [show 8*(j.val+1) = 8+8*j.val by omega,Nat.shiftRight_add]
      rw [Nat.shiftRight_eq_div_pow _ 8]
      simp [show 2^8 = 256 by decide,Nat.add_mul_div_left, Nat.div_eq_of_lt b.toNat_lt]

/-- Reconstructing little-endian bytes preserves leading zero bytes. -/
theorem le_littleNat (v : Bytes n) : le n (littleNat v.toArray) = v := by
  apply Vector.toList_inj.mp
  have h := digitExpansion v.toList
  rw [Vector.length_toList (xs := v)] at h
  rwa [littleNat_list]

private theorem boundedMagnitude (bs : List UInt8) : magnitude bs < 2^(8*bs.length) := by
  induction bs with
  | nil => decide
  | cons b tail h =>
    change b.toNat + 256*magnitude tail < 2^(8*(tail.length+1))
    rw [Nat.mul_add,Nat.mul_one,Nat.pow_add]
    have := b.toNat_lt
    omega

theorem le_injective_of_lt {x y n : Nat} (hx : x < 2^(8*n)) (hy : y < 2^(8*n))
    (eqn : le n x = le n y) : x = y := by
  suffices h : BitVec.ofNat (8*n) x = BitVec.ofNat (8*n) y by
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using
      congrArg BitVec.toNat h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i/8 < n := by omega
  have h := congrArg (fun b : Bytes n => (b[i/8]).toBitVec.getLsbD (i%8)) eqn
  simp only [le, Vector.getElem_ofFn] at h
  change (BitVec.ofNat 8 (x >>> (8*(i/8)))).getLsbD (i%8) =
    (BitVec.ofNat 8 (y >>> (8*(i/8)))).getLsbD (i%8) at h
  simpa only [BitVec.getLsbD_ofNat,decide_eq_true (show i%8 < 8 by omega),
    decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,Nat.div_add_mod] using h

private theorem littleNatBound (v : Bytes n) : littleNat v.toArray < 2^(8*n) := by
  simpa only [littleNat_list,Vector.length_toList] using boundedMagnitude v.toList

theorem littleNat_le (n x : Nat) (h : x < 2^(8*n)) : littleNat (le n x).toArray = x :=
  le_injective_of_lt (littleNatBound _) h (le_littleNat _)

private def decodeField (v : Bytes 32) : Option Base :=
  let x := littleNat v.toArray
  if h : x < baseModulus then some ⟨x,h⟩ else none

/-- Decode the fixed Recovery public record. Noncanonical field encodings
fail at the affected coordinate. Every 64-bit signed net pattern is accepted. -/
def decode (raw : Bytes 200) : Option Statement := do
  let (pre, sigHash) := halves 168 32 raw
  let (pre, net) := halves 160 8 pre
  let (pre, cm1) := halves 128 32 pre
  let (pre, cm0) := halves 96 32 pre
  let (pre, nf1) := halves 64 32 pre
  let (anchor, nf0) := halves 32 32 pre
  let nf0 ← decodeField nf0
  let nf1 ← decodeField nf1
  let cm0 ← decodeField cm0
  let cm1 ← decodeField cm1
  return ⟨anchor,(fun j => if j = 0 then nf0 else nf1),
    (fun j => if j = 0 then cm0 else cm1),BitVec.ofNat 64 (littleNat net.toArray),sigHash⟩

private theorem decodeField_le (x : Base) : decodeField (le 32 x.val) = some x := by
  have h := Nat.lt_trans x.isLt (by decide : baseModulus < 2^(8*32))
  simp [decodeField,littleNat_le 32 x.val h,x.isLt]

private theorem encodeField_of_decode {v : Bytes 32} {x : Base} (h : decodeField v = some x) :
    le 32 x.val = v := by
  dsimp only [decodeField] at h
  split at h
  · cases h
    exact le_littleNat _
  · contradiction

private theorem exists_append (n m : Nat) (v : Bytes (n+m)) :
    ∃ a : Bytes n, ∃ b : Bytes m, v = a++b :=
  ⟨(halves n m v).1,(halves n m v).2,(append_halves v).symm⟩

/-- Every valid field representative and every net bit pattern round trips. -/
theorem decode_encode (s : Statement) : decode s.encode = some s := by
  have hn := littleNat_le 8 s.net.toNat s.net.isLt
  unfold encode decode
  simp only [halves_append,decodeField_le,bind,Option.bind,hn,BitVec.ofNat_toNat,pure,Option.some.injEq]
  have two (f : Fin 2 → Base) : (fun j => if j = 0 then f 0 else f 1) = f :=
    funext (Fin.forall_fin_two.mpr ⟨by simp,by simp⟩)
  rw [two,two]
  simp

/-- Successful decoding preserves the exact supplied bytes, including SigHash. -/
theorem encode_of_decode {raw : Bytes 200} {s : Statement} (h : decode raw = some s) :
    s.encode = raw := by
  obtain ⟨pre,sig,rfl⟩ := exists_append 168 32 raw
  obtain ⟨pre,net,rfl⟩ := exists_append 160 8 pre
  obtain ⟨pre,c1,rfl⟩ := exists_append 128 32 pre
  obtain ⟨pre,c0,rfl⟩ := exists_append 96 32 pre
  obtain ⟨pre,n1,rfl⟩ := exists_append 64 32 pre
  obtain ⟨a,n0,rfl⟩ := exists_append 32 32 pre
  simp only [decode,halves_append,bind,Option.bind] at h
  cases hn0 : decodeField n0 with
  | none => simp [hn0] at h
  | some nf0 =>
    cases hn1 : decodeField n1 with
    | none => simp [hn0,hn1] at h
    | some nf1 =>
      cases hc0 : decodeField c0 with
      | none => simp [hn0,hn1,hc0] at h
      | some cm0 =>
        cases hc1 : decodeField c1 with
        | none => simp [hn0,hn1,hc0,hc1] at h
        | some cm1 =>
          simp only [hn0,hn1,hc0,hc1] at h
          cases h
          simp [encode,encodeField_of_decode hn0,encodeField_of_decode hn1,
            encodeField_of_decode hc0,encodeField_of_decode hc1,
            Nat.mod_eq_of_lt (littleNatBound net),le_littleNat]

theorem decode_eq_some_iff {raw : Bytes 200} {s : Statement} :
    decode raw = some s ↔ s.encode = raw :=
  ⟨encode_of_decode, fun h => h ▸ decode_encode s⟩

/-- The four published 32-byte coordinates in ABI order, following the anchor. -/
def coordinateBytes (raw : Bytes 200) (field : Fin 4) : Bytes 32 :=
  Vector.ofFn fun i => raw[32*(1+field.val)+i.val]'(by omega)

private theorem coordinateBytes_parts (a n0 n1 c0 c1 : Bytes 32) (net : Bytes 8) (sig : Bytes 32)
    (k : Fin 4) : coordinateBytes (a++n0++n1++c0++c1++net++sig) k =
    (#[n0,n1,c0,c1][k.val]'(by simp)) := by
  obtain ⟨k,hk⟩ := k
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> apply Vector.ext <;> intro i hi
  all_goals
    simp only [coordinateBytes,Vector.getElem_ofFn,Nat.reduceAdd,Nat.reduceMul]
    repeat first
      | rw [Vector.getElem_append_left (by omega)]
      | rw [Vector.getElem_append_right (by omega) (by omega)]
    simp

/-- For arbitrary verifier bytes, supplying the four canonical field representatives
constructs a typed statement while preserving all anchor, net and SigHash bytes. -/
theorem decode_of_coordinates (raw : Bytes 200) (nf cm : Fin 2 → Base)
    (hn : ∀ j : Fin 2, coordinateBytes raw ⟨j.val,by omega⟩ = le 32 (nf j).val)
    (hc : ∀ j : Fin 2, coordinateBytes raw ⟨2+j.val,by omega⟩ = le 32 (cm j).val) :
    ∃ s, decode raw = some s ∧ s.encode = raw ∧ s.nullifier = nf ∧ s.commitmentX = cm := by
  obtain ⟨pre,sig,rfl⟩ := exists_append 168 32 raw
  obtain ⟨pre,net,rfl⟩ := exists_append 160 8 pre
  obtain ⟨pre,c1,rfl⟩ := exists_append 128 32 pre
  obtain ⟨pre,c0,rfl⟩ := exists_append 96 32 pre
  obtain ⟨pre,n1,rfl⟩ := exists_append 64 32 pre
  obtain ⟨a,n0,rfl⟩ := exists_append 32 32 pre
  have h₀ := hn 0; have h₁ := hn 1
  have h₂ := hc 0; have h₃ := hc 1
  rw [coordinateBytes_parts] at h₀ h₁ h₂ h₃
  change n0 = _ at h₀; change n1 = _ at h₁; change c0 = _ at h₂; change c1 = _ at h₃
  subst n0; subst n1; subst c0; subst c1
  let s : Statement := ⟨a,nf,cm,BitVec.ofNat 64 (littleNat net.toArray),sig⟩
  have dec : decode (a ++ le 32 (nf 0).val ++ le 32 (nf 1).val ++ le 32 (cm 0).val ++
      le 32 (cm 1).val ++ net ++ sig) = some s := by
    simp only [decode,halves_append,decodeField_le,bind,Option.bind,pure,s]
    have two (f : Fin 2 → Base) : (fun j => if j = 0 then f 0 else f 1) = f :=
      funext (Fin.forall_fin_two.mpr ⟨by simp,by simp⟩)
    rw [two,two]
  exact ⟨s,dec,encode_of_decode dec,rfl,rfl⟩

end RecoveryJoinSplit.Statement
