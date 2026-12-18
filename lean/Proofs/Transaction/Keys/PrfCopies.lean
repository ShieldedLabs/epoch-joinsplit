import Proofs.Transaction.Keys.ParentWitness
import Proofs.Transaction.Notes.FrameExport

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyParent
open HashBased RecoveryJoinSplit TransferPrf RecoveryBlake2 PackedAdder PoseidonProof

def digestPin (j : Fin 4) := match j.val with
  | 0 => 257 | 1 => 2049 | 2 => 2817 | _ => 3585

def reducedPin (j : Fin 4) := match j.val with
  | 0 => 769 | 1 => 2561 | 2 => 3329 | _ => 4097

def sites {C} (prf : Groups C) (key : ChipGroup) (j : Fin 4) : Calls × Reducer :=
  let u := Use.key j
  (⟨prf.compression,prf.hash.group,u.first,keyRecord key 1024 2561 3329 j⟩,
   ⟨key,0,digestPin j,(prf.reducer u.isBase).group,u.reducerIndex,reducedPin j⟩)

private theorem Values.digestBit {l s t w} (v : Values l s t w) (j : Fin 4) (k : Fin 512) :
    w (digestPin j+k.val)=(NoteParent.digest (material s t (.key j))).testBit k.val := by
  fin_cases j
  · exact v 1 k.val k.isLt
  · exact v 4 k.val k.isLt
  · exact v 6 k.val k.isLt
  · exact v 8 k.val k.isLt

private theorem Values.reducedBit {l s t w} (v : Values l s t w) (j : Fin 4) (k : Fin 255) :
    w (reducedPin j+k.val)=(reduced (material s t (.key j)) (.key j)).testBit k.val := by
  fin_cases j
  · exact v 2 k.val k.isLt
  · exact v 5 k.val k.isLt
  · exact v 7 k.val k.isLt
  · exact v 9 k.val k.isLt

private theorem natWord {w start x} (limit : x<2^255) (read : ∀ k : Fin 255, w (start+k.val)=x.testBit k.val) :
    natAt w start=x := by
  apply Nat.eq_of_testBit_eq;intro k
  rw [natAt,BitVec.testBit_toNat]
  by_cases lo : k<255
  · rw [Canonical.value,decode_bit _ _ lo]
    simpa [consecutive,parity] using read ⟨k,lo⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega),Nat.testBit_lt_two_pow]
    exact limit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

attribute [local irreducible] Orchard.parameters keys expandSeed
set_option maxRecDepth 8192

/-- Both the internal expansion and Sinsemilla see these key coordinates. -/
theorem Values.hashOperands {l s t w} (v : Values l s t w) :
    let k := keys Orchard.parameters t.spendingKey
    natAt w 1024 = k.authorizationPoint.extract.val ∧ natAt w 2561 = k.nk.val := by
  let k := keys Orchard.parameters t.spendingKey
  have auth : natAt w 1024=k.authorizationPoint.extract.val := by
    apply natWord (k.authorizationPoint.extract.isLt.trans (by decide))
    intro i
    have q := v 3 i.val (by change i.val<510;omega)
    exact q.trans (akBit _ i)
  have nk : natAt w 2561=k.nk.val := by
    apply natWord (k.nk.isLt.trans (by decide));intro i
    have q := v.reducedBit 1 i
    unfold k keys
    exact q
  exact ⟨auth,nk⟩

/-- Recover the personalized byte arrays of all four key expansions from
the packed key frame, including the little-endian internal-scope key seed. -/
theorem Values.record {C : ChipCircuit} {key l s t} {W : Witness C.numWords} (v : Values l s t (key.pinVal W 0)) (j : Fin 4) :
    (keyRecord key 1024 2561 3329 j).bytes W=(material s t (.key j)).message := by
  let w := key.pinVal W 0
  let ext := RecoveryJoinSplit.scalar (expandSeed t.spendingKey 8)
  let recd := keyRecord key 1024 2561 3329 j
  have seed : KeyDerivation.spendingKey w=t.spendingKey := by
    apply Path.bytesEq;intro i hi
    rw [KeyDerivation.spendingKey,Path.readBit _ _ _ _ hi]
    exact v 0 i (by exact hi)
  obtain ⟨auth,nk⟩ := v.hashOperands
  have external : natAt w 3329=ext.val := by
    apply natWord (ext.isLt.trans (by decide));intro i
    have q := v.reducedBit 2 i
    exact q
  change (PrfExport.seedBytes recd W).toArray ++ #[recd.tag] ++ (PrfExport.dataBytes recd W).toArray=_
  by_cases short : j.val<3
  · rw [show PrfExport.seedBytes recd W=_ from KeyDerivation.seedOnly W key 1024 2561 3329 j short,seed,
      show (PrfExport.dataBytes recd W).toArray=_ from KeyDerivation.emptyData W key 1024 2561 3329 j short]
    simp [recd,keyRecord,material,Material.message,short]
  · have last : j=3 := Fin.ext (by change j.val=3;omega)
    subst j
    rw [show PrfExport.seedBytes recd W=_ from KeyDerivation.internalSeed W key 1024 2561 3329,external,
      show PrfExport.dataBytes recd W=_ from KeyDerivation.internalData W key 1024 2561 3329,auth,nk]
    rfl

def Copies {C} (prf : Groups C) (key : ChipGroup) (ix : PortIndex) (W : Witness C.numWords) := ∀ j,
  let (c,r) := sites prf key j
  Inputs (C:=C) c ix 0 true W ∧
  (∀ k : Fin 512, Path.ZeroLane W (ix (equation (key.pinRef 0 (r.retPin+k.val))
    (returned c.chip c.group c.first k))) ∧
    Path.ZeroLane W (ix (equation (r.group.pinRef r.invocation (1+k.val)) (wire key 0 (r.retPin+k.val))))) ∧
  ∀ k : Fin 255, Path.ZeroLane W (ix (equation (key.pinRef 0 (r.resultPin+k.val)) (wire r.group r.invocation (771+k.val))))

/-- For all 4 key expansions, the physical input, digest and remainder copy
lanes evaluate to zero in the same assignment as the key frame. -/
theorem copies {C prf s t W} (placed : @TransferPrf.Placed C prf s t W) (ck : RecoveryBlake2.check prf.compression)
    {l key} (v : Values l s t (key.pinVal W 0)) (unit : W.bit 0 0=true) (ix : PortIndex)
    (checks : ∀ j, let (c,r) := sites prf key j; c.checkCalls C ix=true ∧ r.check c C ix=true ∧ Reduction.resultCheck r C ix=true) :
    Copies prf key ix W := by
  intro j
  let p := placed (.key j)
  let c := (sites prf key j).1
  let r := (sites prf key j).2
  let m := material s t (.key j)
  have h := checks j
  change c.checkCalls C ix=true ∧ r.check c C ix=true ∧ Reduction.resultCheck r C ix=true at h
  have size : c.record.size≤95 := by by_cases small : j.val<3 <;> simp [c,sites,keyRecord,small]
  have short : c.two=false := decide_eq_false (Nat.not_lt.mpr size)
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1).1).2
  rw [short] at first
  have msg : c.record.bytes W=m.message := v.record j
  have length : m.message.size=33+c.record.size := msg ▸ c.record.bytes_size W
  have block₀ : HonestBlock c.chip (c.group.pinVal W (c.first+0)) personalCV (block (c.record.bytes W) 0) (c.count 0) true := by
    rw [msg,Calls.count,Nat.min_eq_left (by omega),←length];exact p.onlyBlock rfl
  refine ⟨block₀.copies first unit (fun k => (evalConstOfUnit unit _).symm),?_,?_⟩
  · intro k
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2.1 k (List.mem_finRange _))
    have digest := p.digestBit ck k
    constructor
    · have last : c.first+c.lastIndex=c.first := by simp [Calls.lastIndex,short]
      rw [last] at a
      apply NoteParent.copied a
      rw [evalReturned]
      exact (v.digestBit j k).trans digest.symm
    · apply NoteParent.copied b
      simp only [wire,eval,Bool.xor_false]
      exact (p.digest k).trans (digest.trans (v.digestBit j k).symm)
  · intro k
    apply NoteParent.copied (List.all_eq_true.mp h.2.2 k (List.mem_finRange _))
    simp only [wire,eval,Bool.xor_false]
    exact (v.reducedBit j k).trans (p.remainderBit k).symm

end Ironwood.R1CS.Circuit.JoinSplit.KeyParent
