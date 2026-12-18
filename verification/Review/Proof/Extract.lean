import Review.Proof.Output
import Review.Knowledge
import Proofs.Transaction.Public.LittleEndian

noncomputable section
namespace Review
open Ironwood R1CS

theorem publicBits_eq (x : Security.Public) : publicBits x = Boundary.statementBits x := by
  funext j
  let i := j.val
  change (if i < 64 then decide (i = 0) else ((⟨x.toArray⟩ : ByteArray)[i/8-8]?.getD 0).toBitVec.getLsbD (i%8)) =
    (Circuit.JoinSplit.Public.pack x).bit (i/64) (i%64)
  by_cases h : i < 64
  · rw [ite_eq_left h,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    simp [Witness.bit,Circuit.JoinSplit.Public.pack,BitVec.getLsbD_one]
  rw [ite_eq_right h,Witness.bit]
  split
  · rename_i e
    let k : Fin 8 := ⟨i%64/8,by omega⟩
    have hyp := readLe64_lane ⟨x.toArray⟩ (8*(i/64-1)) k
    rw [show 8*(i/64-1)+k.val = i/8-8 by dsimp [k]; omega] at hyp
    have b : laneByte (readLe64 ⟨x.toArray⟩ (8*(i/64-1))) k = (⟨x.toArray⟩ : ByteArray)[i/8-8]?.getD 0 := hyp
    rw [← b,Circuit.JoinSplit.Public.pack,ite_eq_right (by simp; omega)]
    simp only [laneByte,BitVec.getLsbD_extractLsb',show i%8 < 8 from Nat.mod_lt _ (by decide),
      decide_true,Bool.true_and]
    congr 1
    dsimp [k]
    omega
  · rename_i e
    have high : 200 ≤ i/8-8 := by omega
    rw [getElem?_neg _ _ (by simpa [ByteArray.size] using (not_lt.mpr high))]
    simp
end Review

namespace Review.Extract
open Ironwood Boundary R1CS.Circuit.JoinSplit Commitment
open Composition Inner
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 5000
open scoped Classical

abbrev table := Backward.table View.log View.exits
abbrev pub := fun v : View => statementBits v.statement
variable (groups : RootGroups) (atWord : Fin N → Option Slot)
def packed (v : View) := Layout.restore atWord (pub v) (table v)
def compute (v : View) := Output.read groups (readPacked (packed atWord v))

theorem backward : Cost View.log inputs table Backward.price := by
  simp only [inputs,exitInputs,publicBits_eq]
  apply Backward.cost <;> apply Cost.input <;>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto

section
variable {U : Type} {history : U → History} {g : Bank U}
    {bits : U → Fin (N*128) → Bool} {word : U → Word}
    (hp : Cost history g bits 0) (ht : Cost history g word 0)
include hp ht

private theorem fieldBit (u : Fin N) (k : ℕ) (hk : k < 128) :
    Cost history g (fun v => (LaneCodec.bits (Layout.restore atWord (bits v) (word v) u)).getLsbD k) 1 := by
  unfold Layout.restore
  by_cases b : u.val < 13
  · simp only [ite_eq_left b,packed_bits,BitVec.getLsbD_append]
    by_cases d : k < 64
    · simp only [ite_eq_left d]
      exact ((hp.atIdx (finProdFinEquiv (u,(⟨k,d⟩ : Fin 64).castAdd 64))).pad
        (by decide : 0 ≤ 1)).rewrite fun v => (R1CS.getLsbD_pack64 (fun i => bits v (finProdFinEquiv (u,i.castAdd 64))) ⟨k,d⟩).symm
    · simp only [ite_eq_right d]
      let j : Fin 64 := ⟨k-64,by omega⟩
      exact ((hp.atIdx (finProdFinEquiv (u,Fin.natAdd 64 j))).pad
        (by decide : 0 ≤ 1)).rewrite fun v => (R1CS.getLsbD_pack64 (fun i => bits v (finProdFinEquiv (u,Fin.natAdd 64 i))) j).symm
  · simp only [ite_eq_right b]
    cases atWord u with
    | none => exact (Cost.fixed ((LaneCodec.bits 0).getLsbD k)).pad (by decide : 0 ≤ 1)
    | some i => exact ((ht.atIdx i.1).atIdx i.2).bit k

private theorem pin (i k : ℕ) :
    Cost history g (fun v => (readPacked (Layout.restore atWord (bits v) (word v))).bit i k) 1 := by
  unfold R1CS.Witness.bit
  by_cases b : i < 2^21
  · simp only [dite_eq_left b,readPacked,half]
    let u : Fin N := ⟨i/2,by unfold N; omega⟩
    by_cases hk : k < 64
    · by_cases d : i % 2 = 0
      · simp only [ite_eq_left d,BitVec.getLsbD_setWidth,decide_eq_true hk,Bool.true_and]
        exact fieldBit atWord hp ht u k (by omega)
      · simp only [ite_eq_right d,BitVec.getLsbD_extractLsb',decide_eq_true hk,Bool.true_and]
        exact fieldBit atWord hp ht u (64+k) (by omega)
    · simp only [BitVec.getLsbD_of_ge _ _ (le_of_not_gt hk)]
      exact (Cost.fixed _).pad (by decide : 0 ≤ 1)
  · simp only [dite_eq_right b]
    exact (Cost.fixed _).pad (by decide : 0 ≤ 1)

theorem readCost :
    Cost history g (fun v => Output.read groups
      (readPacked (Layout.restore atWord (bits v) (word v)))) 32768 :=
  Output.cost groups fun _ _ _ => pin atWord hp ht _ _
end

theorem cost : Cost View.log inputs (compute groups atWord) (2^54) := by
  refine Cost.pad (backward.use ?_) Backward.small
  intro t inc prev
  have src : Cost View.log inputs pub 0 := by
    simp only [inputs,exitInputs,publicBits_eq]
    exact .input (Set.mem_insert ..)
  exact readCost groups atWord (src.more inc) prev

end Review.Extract
