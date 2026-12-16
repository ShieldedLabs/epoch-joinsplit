import Proofs.Arithmetic.Field.Family
import Proofs.Hash.Poseidon.Add
import Proofs.Arithmetic.Residues.BatchFrame

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open PackedAdder Reduction ResidueIdentity ResidueFold Matrix
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

def matrixArgs : List Span := [⟨1,255⟩,⟨256,255⟩,⟨511,255⟩]
def partialArgs : List Span := [⟨2044,255⟩,⟨2812,255⟩,⟨3580,255⟩]

def outputWord (d : ChipDef) (w : Nat → Bool) (i : Fin 3) :=
  decode w (fun j => (d.output[i.val*255+j]?.getD #[]).toList) 255

theorem outputWord_returned {d : ChipDef} {ptr : Nat → Nat} (out : d.output=Array.ofFn (fun k : Fin 765 => #[ptr (k.val/255)+k.val%255]))
    (w : Nat → Bool) (i : Fin 3) : (outputWord d w i).toNat=natAt w (ptr i.val) := by
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := i.isLt
  have bound : i.val*255+j<765 := by omega
  simp only [outputWord,Canonical.value,decode_bit _ _ hj,out,Array.getElem?_ofFn,bound,↓reduceDIte,Option.getD_some,
    consecutive,show (i.val*255+j)/255=i.val by omega,show (i.val*255+j)%255=j by omega]

private theorem transported {w z : Nat → Bool} {base p} (h : Agree base w z) (small : p+255≤base) :
    natAt z p=natAt w p := preserveWord h small

theorem matrixFrame_complete {d : ChipDef} {m : M} {plans : Nat → ResidueIdentity.Schedule}
    (c : BatchRegion d.body 0 766 2302 matrixArgs) (valid : (Arithmetic.matrix m).certified d.body plans)
    (out : (Arithmetic.matrix m).usesReturns d) (w : Nat → Bool) (one : w 0=true)
    (vals : Nat → F) (inputs : ∀ i<3, natAt w (operandPin i)=(vals i).val) :
    ∃ v, Agree 766 w v ∧ ∀ z, Agree c.block.stop.2 v z →
      d.body.LocalHolds z ∧ ∀ i : Fin 3, (outputWord d z i).toNat=((Arithmetic.matrix m).value vals i.val).val := by
  have head : canonicalInputs matrixArgs w := by
    intro x hx
    simp only [matrixArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact (inputs 0 (by decide)).trans_lt (ZMod.val_lt _)
    · exact (inputs 1 (by decide)).trans_lt (ZMod.val_lt _)
    · exact (inputs 2 (by decide)).trans_lt (ZMod.val_lt _)
  obtain ⟨v,kv,accept⟩ := c.complete w one head
  refine ⟨v,kv,fun z ext => ?_⟩
  have keep := agree_trans kv (agree_lower ext (c.shape.2.trans c.block.pins))
  have unit := (keep 0 (by decide)).symm.trans one
  have sat : d.body.LocalHolds z := fun e => (accept z ext).1 e.val (by omega) e.isLt
  refine ⟨sat,fun i => ?_⟩
  rw [outputWord_returned (beq_iff_eq.mp out) z i]
  have known := arithmeticFamily_sound valid z sat unit i.val i.isLt
  have h (j : Nat) (hj : j<3) : (natAt z (operandPin j) : F) = vals j := by
    rw [transported keep (by dsimp [operandPin];omega),inputs j hj,ZMod.natCast_zmod_val]
  simpa only [Arithmetic.value,h 0 (by decide),h 1 (by decide),h 2 (by decide)] using known

private def plusAt (b : ChipBody) (i : Nat) := FieldAdd.check b (768*i) (1+255*i) (766+255*i)
  (1531+768*i) (1787+768*i) (2044+768*i) RecoveryJoinSplit.baseModulus

private theorem firstAdds {b : ChipBody} (w : Nat → Bool) (one : w 0=true) {v c : V}
    (state : ∀ i : Fin 3, natAt w (1+255*i.val)=(v i).val)
    (constant : ∀ i : Fin 3, natAt w (766+255*i.val)=(c i).val)
    (valid : ∀ i<3, plusAt b i) (n : Nat) (count : n≤3) :
    ∃ u, Agree 1531 w u ∧ ∀ z, Agree (1531+768*n) u z → PrefixHolds b z (768*n) ∧
      ∀ i<n, natAt z (2044+768*i)<PastaResidues.pallas := by
  induction n with
  | zero => exact ⟨w,fun _ _ => rfl,fun _ _ => ⟨fun _ h => by omega,fun _ h => by omega⟩⟩
  | succ n ih =>
    have inside : n<3 := by omega
    let j : Fin 3 := ⟨n,inside⟩
    obtain ⟨u,ku,accept⟩ := ih (by omega)
    have a := (transported ku (by omega : (1+255*n)+255≤1531)).trans (state j)
    have d := (transported ku (by omega : (766+255*n)+255≤1531)).trans (constant j)
    have cert : FieldAdd.check b (768*n) (1+255*n) (766+255*n)
        (1531+768*n) ((1531+768*n)+256) ((1531+768*n)+513) RecoveryJoinSplit.baseModulus := by
      simpa only [plusAt,Nat.add_right_comm] using valid n inside
    obtain ⟨t,kt,here⟩ := FieldAdd.complete cert (by decide) u ((ku 0 (by decide)).symm.trans one)
      (by omega) (by omega) (v j).val (c j).val a d (ZMod.val_lt _) (ZMod.val_lt _)
    refine ⟨t,agree_trans ku (agree_lower kt (by omega)),fun z ext => ?_⟩
    have ext' : Agree ((1531+768*n)+768) t z := by simpa only [Nat.mul_succ,Nat.add_assoc] using ext
    have old := agree_trans kt (agree_lower ext' (by omega))
    obtain ⟨prior,outputs⟩ := accept z old
    obtain ⟨ret,gates⟩ := here z ext'
    constructor
    · intro i hi
      rw [Nat.mul_succ] at hi
      by_cases lo : i<768*n
      · exact prior i lo
      · exact (show 768*n+(i-768*n)=i by omega) ▸ gates _ (by omega)
    · intro i hi
      by_cases lo : i<n
      · exact outputs i lo
      · have idx : i=n := by omega
        rw [idx,show 2044+768*n=1531+768*n+513 by omega]
        exact ret.trans_lt (Nat.mod_lt _ (by decide))

theorem fusedFrame_complete {d : ChipDef} {a : Fused} (cert : BatchRegion d.body 2304 3835 6391 partialArgs)
    (ok : a.check d.body) (out : fusedReturns d) (w : Nat → Bool) (one : w 0=true)
    (v c : V) (state : ∀ i : Fin 3, natAt w (1+255*i.val)=(v i).val)
    (constant : ∀ i : Fin 3, natAt w (766+255*i.val)=(c i).val) :
    ∃ u, Agree 1531 w u ∧ ∀ z, Agree cert.block.stop.2 u z →
      d.body.LocalHolds z ∧ ∀ i : Fin 3, (outputWord d z i).toNat=((a.m *ᵥ sbox false (v+c)) i).val := by
  have cfg := ok
  simp only [Fused.check,Bool.and_eq_true] at cfg
  have plus (j : Nat) (hj : j<3) := List.all_eq_true.mp cfg.1.1.2 (⟨j,hj⟩ : Fin 3) (List.mem_finRange _)
  obtain ⟨u,ku,adds⟩ := firstAdds w one state constant plus 3 (by decide)
  have head : canonicalInputs partialArgs u := by
    have prior := (adds u (fun _ _ => rfl)).2
    intro x hx
    simp only [partialArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact prior 0 (by decide)
    · exact prior 1 (by decide)
    · exact prior 2 (by decide)
  obtain ⟨s,ks,ready⟩ := cert.complete u ((ku 0 (by decide)).symm.trans one) head
  have keep := agree_trans ku (agree_lower ks (by decide))
  refine ⟨s,keep,fun z ext => ?_⟩
  have low := agree_trans ks (agree_lower ext (cert.shape.2.trans cert.block.pins))
  have original := agree_trans ku (agree_lower low (by decide))
  have sat : d.body.LocalHolds z := by
    intro e
    by_cases first : e.val<2304
    · exact (adds z low).1 _ first
    · exact (ready z ext).1 e.val (by omega) e.isLt
  refine ⟨sat,fun i => ?_⟩
  rw [outputWord_returned (ptr := fun j => fusedOutput (Fin.ofNat 3 j)) (beq_iff_eq.mp out) z i]
  simpa only [Fin.ofNat_val_eq_self] using fusedFrame_sound ok sat ((original 0 (by decide)).symm.trans one) v c
    (fun j => (transported original (by have := j.isLt;omega)).trans (state j))
    (fun j => (transported original (by have := j.isLt;omega)).trans (constant j)) i

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
