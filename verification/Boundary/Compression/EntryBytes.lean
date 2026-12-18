import Boundary.Compression.EntryReplay
import Ironwood.Verifier.Recovery

/-! Identify the two streaming inputs with the public word list, the
digest and the field values returned by the fixed-size parser. -/
noncomputable section
namespace Ironwood.Boundary.Entry
open Drift FiatShamir.Blake3 Ironwood.Commitment Ironwood.Verifier
open R1CS.Circuit.JoinSplit
open Channel (Bytes)
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def le64 (x : BitVec 64) : Bytes :=
  List.ofFn fun i : Fin 8 => x.extractLsb' (8*i.val) 8

def le128 (w : Word) : Bytes :=
  le64 (BitVec.ofFin (Query.halves w).1) ++ le64 (BitVec.ofFin (Query.halves w).2)

theorem pair (a b : BitVec 64) : le128 (b ++ a) = le64 a ++ le64 b := by
  have low : BitVec.ofFin (Query.halves (b ++ a)).1 = a := by
    apply BitVec.eq_of_toNat_eq
    change (Query.halves _).1.val = _
    rw [Query.low,BitVec.toNat_append_eq_mul_add,Nat.mul_add_mod',Nat.mod_eq_of_lt a.isLt]
  have high : BitVec.ofFin (Query.halves (b ++ a)).2 = b := by
    apply BitVec.eq_of_toNat_eq
    change (Query.halves _).2.val = _
    rw [Query.high,BitVec.toNat_append_eq_mul_add,Nat.mul_comm b.toNat,Nat.mul_add_div (by decide : 2^64 > 0),Nat.div_eq_of_lt a.isLt,
      Nat.add_zero]
  rw [le128,low,high]

theorem limbs (b : Block) {n : ℕ} (hn : n ≤ 8) :
    wire b n =
      (List.ofFn fun i : Fin n => le64 (BitVec.ofFin (Query.eight b ⟨i.val,by omega⟩))).flatten := by
  rw [wire,List.ofFn_congr (Nat.mul_comm 8 n),List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [Fin.val_cast,show (i.val*8+j.val)/8%8 = i.val by omega,
    show (i.val*8+j.val)%8 = j.val by omega]

theorem quad (b : Block) :
    wire b 8 = le128 b.1.1 ++ le128 b.1.2 ++ le128 b.2.1 ++ le128 b.2.2 := by
  rw [limbs b le_rfl]
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,
    le128,List.append_assoc]
  rfl

def words (x : Security.Public) := List.ofFn fun i => UInt64.ofBitVec (Public.pack x i)
def publicBytes (ws : List UInt64) := ws.flatMap fun w => le64 w.toBitVec
def rootBytes (r : Digest) := le128 r.1 ++ le128 r.2
def commitmentBytes (r : Verifier.Recovery.FirstCommitment) := le128 r.basis ++ rootBytes r.digest
def fields (xs : List Inner.GF128) := xs.flatMap fun y => le128 (LaneCodec.bits y)
def answers (v : Values) := List.ofFn fun i => Recovery.value (v i)

theorem fields_eq (v : Values) : fields (answers v) = answerBytes v := by
  have tail : answerTail v = le128 (v 0) ++ le128 (v 1) := by
    rw [answerTail,limbs _ (by decide)]
    simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,
      le128,List.append_assoc]
    rfl
  simp only [fields,answers,List.ofFn_succ,List.ofFn_zero,List.flatMap_cons,List.flatMap_nil,
    Recovery.value,Equiv.apply_symm_apply,List.append_nil,answerBytes,tail]
  rfl

theorem public_eq (x : Security.Public) (r : Verifier.Recovery.FirstCommitment) :
    publicBytes (words x) ++ commitmentBytes r = headerBytes x r := by
  have group (i : Fin 4) (lt : i.val < 3) :
      wire (Header.blocks x r i) 8 =
        (List.ofFn fun j : Fin 8 => le64 (Header.padded x (8*i.val+j.val))).flatten := by
    rw [quad]
    let w := fun j => Header.padded x (8*i.val+j)
    have form : Header.blocks x r i =
        ((w 1 ++ w 0,w 3 ++ w 2),(w 5 ++ w 4,w 7 ++ w 6)) := by
      have step (j : Fin 4) :
          LaneCodec.quad.symm (Header.blocks x r i) j = w (2*j.val+1) ++ w (2*j.val) := by
        rw [Header.blocks,Equiv.symm_apply_apply,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
        simp only [w,Nat.add_assoc]
      exact Prod.ext (Prod.ext (step 0) (step 1)) (Prod.ext (step 2) (step 3))
    rw [form]
    simp only [pair,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.append_assoc]
    rfl
  have tail : wire (Header.blocks x r (Fin.last 3)) 8 =
      le64 (Header.padded x 24) ++ le64 (Header.padded x 25) ++ commitmentBytes r := by
    rw [limbs _ (by decide)]
    have h := pair (Header.padded x 24) (Header.padded x 25)
    rw [← h]
    simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,
      commitmentBytes,rootBytes,le128,List.append_assoc]
    rfl
  rw [headerBytes,frame,tail]
  simp only [Fin.init]
  rw [group _ (by decide),group _ (by decide),group _ (by decide)]
  simp only [words,publicBytes,List.ofFn_succ,List.ofFn_zero,List.flatMap_cons,List.flatMap_nil,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  rfl

def nonce (a : Recovery.Frame) : BitVec 64 := (a.nonces 0).toBitVec.setWidth 64

theorem nonce_lt (a : Recovery.Frame) : (nonce a).toNat < 2^16 := by
  rw [nonce,BitVec.toNat_setWidth_of_le (by decide)]
  exact BitVec.isLt _

def trace (f : Channel.Table) (d : Digest) (x : Security.Public) (a : Recovery.Frame) :=
  calls f d x a.commitment a.answers (nonce a)

end Ironwood.Boundary.Entry
