import Rust.InnerParser
import Rust.Statement
import Boundary.Compression.EntryBytes

/-! Wire order differs from absorption order. Relate the fixed offsets to
the statement, root, answers and nonce used by the first two draws. -/
noncomputable section
namespace Ironwood.Verifier.Rust.EntryCodec
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.codec Ironwood.Boundary
open Ironwood.Boundary.Entry (le64 le128)
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

def bytes (xs : List U8) := xs.map (·.bv)

def proof (xs : List U8) : ByteArray := ⟨(xs.map fun b => UInt8.ofBitVec b.bv).toArray⟩

@[simp] theorem size (xs : List U8) : (proof xs).size = xs.length := by
  simp [proof,ByteArray.size]

theorem number (xs : List U8) (i n : ℕ) (fit : i+n ≤ (proof xs).size) :
    Drift.Data.readLE (proof xs) i n fit = little (bytes ((xs.drop i).take n)) := by
  have len := fit
  rw [size] at len
  have eq : bytes ((xs.drop i).take n) = List.ofFn fun j : Fin n => xs[i+j.val].bv := by
    apply List.ext_getElem
    · simp [bytes]; omega
    intro j _ _
    simp [bytes]
  rw [eq,little,List.ofFn_eq_map,List.foldr_map]
  unfold Drift.Data.readLE
  congr 1
  funext j a
  simp [proof,ByteArray.getElem_eq_getElem_data]

theorem append_little (a b : Channel.Bytes) :
    little (a ++ b) = little a + 256^a.length * little b := by
  induction a with
  | nil => simp [little]
  | cons x a ih =>
    change x.toNat + 256*little (a ++ b) =
      x.toNat + 256*little a + 256^(a.length+1)*little b
    rw [ih,pow_succ]; ring

theorem limb_value (xs : List U8) (i : ℕ) (fit : i+8 ≤ xs.length) :
    (Fields.limb xs i).toNat = little (bytes ((xs.drop i).take 8)) := by
  have len : (bytes ((xs.drop i).take 8)).length = 8 := by simp [bytes]; omega
  unfold Fields.limb
  rw [BitVec.toNat_setWidth_of_le (by change 8 * (bytes _).length ≤ 64; rw [len])]
  exact value _

theorem field_value (xs : List U8) (i : ℕ) (fit : i+16 ≤ (proof xs).size) :
    Recovery.fieldAt (proof xs) i fit = Fields.limb xs (i+8) ++ Fields.limb xs i := by
  have len := fit
  rw [size] at len
  have split : (xs.drop i).take 16 = (xs.drop i).take 8 ++ (xs.drop (i+8)).take 8 := by
    rw [← List.drop_drop,show 16 = 8+8 from rfl,List.take_add]
  have sz : (bytes ((xs.drop i).take 8)).length = 8 := by simp [bytes]; omega
  rw [Recovery.fieldAt,number,split,show ∀ a b, bytes (a ++ b) = bytes a ++ bytes b from
    fun a b => List.map_append,append_little,sz]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_append_eq_mul_add,limb_value _ _ (by omega),
    limb_value _ _ (by omega),Nat.add_comm,Nat.mul_comm]
  have lt := (Fields.limb xs (i+8) ++ Fields.limb xs i).isLt
  rw [BitVec.toNat_append_eq_mul_add,limb_value _ _ (by omega),limb_value _ _ (by omega)] at lt
  exact Nat.mod_eq_of_lt lt

theorem limb_bytes (xs : List U8) (i : ℕ) (fit : i+8 ≤ xs.length) :
    le64 (Fields.limb xs i) = bytes ((xs.drop i).take 8) := by
  let bs := bytes ((xs.drop i).take 8)
  have len : bs.length = 8 := by simp [bs,bytes]; omega
  change le64 _ = bs
  apply List.ext_getElem
  · simp [le64,len]
  intro j hj hj'
  simp only [le64,List.getElem_ofFn]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have bound : 8*j+k < 64 := by omega
  rw [BitVec.getLsbD_extractLsb',Fields.limb,BitVec.getLsbD_setWidth]
  simp only [decide_eq_true hk,decide_eq_true bound,Bool.true_and]
  change (BitVec.fromLEBytes bs).getLsbD (8*j+k) = _
  rw [BitVec.getLsbD_eq_getElem (by omega),BitVec.fromLEBytes_getElem]
  simp [Byte.testBit,BitVec.testBit_toNat,show (8*j+k)/8 = j by omega,show (8*j+k)%8 = k by omega]

theorem field_bytes (xs : List U8) (i : ℕ) (fit : i+16 ≤ (proof xs).size) :
    le128 (Recovery.fieldAt (proof xs) i fit) = bytes ((xs.drop i).take 16) := by
  have len := fit
  rw [size] at len
  rw [field_value,Entry.pair,limb_bytes _ _ (by omega),limb_bytes _ _ (by omega),
    ← List.drop_drop,show 16 = 8+8 from rfl,List.take_add]
  exact List.map_append.symm

theorem magic_eq (xs : List U8) (tag : (proof xs).extract 0 4 = "RSM3".toUTF8) :
    xs.take 4 = magic := by
  have eq := congrArg (fun a => a.data.toList) tag
  simp only [ByteArray.data_extract,proof,Array.toList_extract,
    List.extract,List.drop_zero,Nat.sub_zero,← List.map_take] at eq
  have inj : Function.Injective (fun x : U8 => UInt8.ofBitVec x.bv) := by
    intro x y same
    exact UScalar.eq_of_val_eq (congrArg UInt8.toNat same)
  apply List.map_injective_iff.mpr inj
  refine eq.trans ?_
  unfold magic epoch_joinsplit.composition.recovery.MAGIC
  rfl

structure Parsed (xs : List U8) (a : Recovery.Frame) : Prop where
  fits : 2004 ≤ xs.length
  tag : xs.take 4 = magic
  root : Entry.rootBytes a.root = bytes ((xs.drop 1922).take 32)
  answers : Entry.answers a.answers =
    List.ofFn fun i : Fin 2 => Fields.field xs (1954+16*i.val)
  nonce : (Entry.nonce a).toNat = xs[1828].val + 256 * xs[1829].val

theorem parsed {xs : List U8} {a : Recovery.Frame} {ws : List UInt64}
    (pass : Recovery.parse ws (proof xs) = some a) : Parsed xs a := by
  simp only [Recovery.parse,_root_.Bind.bind,Option.bind_eq_some_iff] at pass
  obtain ⟨_,_,_,_,_,tag,pass⟩ := pass
  simp only [guard] at tag
  split at tag <;> [skip; contradiction]
  rename_i valid
  split at pass
  · rename_i fit
    obtain rfl := Option.some.inj pass
    have len : 2004 ≤ xs.length := (size xs) ▸ fit
    refine ⟨len,magic_eq xs (eq_of_beq valid),?_,?_,?_⟩
    · dsimp only [Entry.rootBytes]
      rw [field_bytes,field_bytes,← List.drop_drop,show 32 = 16+16 from rfl,List.take_add]
      exact List.map_append.symm
    · unfold Entry.answers
      apply congrArg List.ofFn
      funext i
      dsimp only
      rw [field_value]
      simp only [Recovery.prefixSize,Nat.mul_comm i.val]
      rfl
    · dsimp only [Entry.nonce]
      rw [BitVec.toNat_setWidth_of_le (by decide),number]
      have two : (xs.drop 1828).take 2 = [xs[1828],xs[1829]] := by
        apply List.ext_getElem
        · simp; omega
        intro j _ hj
        simp only [List.length_cons,List.length_nil] at hj
        interval_cases j <;> simp
      change (UInt16.ofNat (little (bytes ((xs.drop 1828).take 2)))).toBitVec.toNat = _
      rw [two]
      simp [bytes,little]
      scalar_tac
  · contradiction

end Ironwood.Verifier.Rust.EntryCodec
