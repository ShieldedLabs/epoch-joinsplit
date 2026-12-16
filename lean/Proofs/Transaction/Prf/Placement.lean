import Proofs.Transaction.Prf.Witness
import Proofs.Transaction.Assembly.Placement

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
open RecoveryJoinSplit RecoveryBlake2 PackedAdder CompiledWitness

/-- All 512 declared digest expressions must read active addressable bits. -/
def outputBound (d : ChipDef) := (List.finRange 512).all fun k =>
  (outputBit d k).all fun p => decide (p≤64*d.body.usedWords)

abbrev Same (b : ChipBody) (z w : Pins) := ∀ p≤64*b.usedWords, z p=w p

private theorem localSame {b : ChipBody} (bounds : b.checkPinBounds) {z w : Pins}
    (eqn : Same b z w) (sat : b.LocalHolds w) : b.LocalHolds z := by
  intro i
  rw [localEq bounds eqn .a,localEq bounds eqn .b,localEq bounds eqn .c]
  exact sat i

private theorem digestSame {d : ChipDef} (bounded : outputBound d) {z w} (same : Same d.body z w) (k : Fin 512) :
    parity z (outputBit d k)=parity w (outputBit d k) := by
  have h := List.all_eq_true.mp bounded k (List.mem_finRange _)
  generalize outputBit d k = ps at h ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    simp only [parity,same _ (of_decide_eq_true a),ih b]

private theorem hashInputSame {d : ChipDef} {z w} (space : 1664≤64*d.body.usedWords) (same : Same d.body z w)
    (j : Nat) (small : j<26) : word z (input j)=word w (input j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [word,input,decode_bit _ _ hk,consecutive,parity,Bool.xor_false]
  exact same _ (by omega)

private theorem chainSame {d : ChipDef} {z w} (space : 1664≤64*d.body.usedWords) (same : Same d.body z w) :
    cv z=cv w := by
  apply Vector.ext; intro j hj
  simpa only [cv,Vector.getElem_ofFn] using hashInputSame space same j (by omega)

attribute [local irreducible] cv message word personalCV block

private theorem blockSame {d z w v m n last} (space : 1664≤64*d.body.usedWords) (pins : d.body.checkPinBounds)
    (same : Same d.body z w) (ok : HonestBlock d w v m n last) : HonestBlock d z v m n last := by
  refine ⟨(same 0 (by omega)).trans ok.unit,localSame pins same ok.holds,(chainSame space same).trans ok.chain,?_,
    (hashInputSame space same 24 (by decide)).trans ok.count,(hashInputSame space same 25 (by decide)).trans ok.flag⟩
  refine Eq.trans ?_ ok.payload
  apply Vector.ext;intro j hj
  simpa only [message,Vector.getElem_ofFn] using hashInputSame space same (8+j) (by omega)

structure Physical (hash red : ChipDef) (m : Material) (u : Use) (first final reducer : Pins) : Prop where
  firstBlock : u.two=true → HonestBlock hash first personalCV (block m.message 0) 128 false
  onlyBlock : u.two=false → HonestBlock hash final personalCV (block m.message 0) m.message.size true
  lastBlock : u.two=true → HonestBlock hash final (cv final) (block m.message 1) m.message.size true
  chain : u.two=true → ∀ k : Fin 512, wordsBit (cv final) k.val=parity first (outputBit hash k)
  reducedBlock : red.body.LocalHolds reducer
  digest : ∀ k : Fin 512, reducer (1+k.val)=parity final (outputBit hash k)
  remainder : Reduction.remainder reducer=reduced m u

theorem Frames.physical {hash red m u} (f : Frames hash red m u)
    (hs : 1664≤64*hash.body.usedWords) (hp : hash.body.checkPinBounds) (out : outputBound hash)
    (rs : 1025≤64*red.body.usedWords) (rp : red.body.checkPinBounds)
    {a z r} (first : u.two=true → Same hash.body a f.initial) (final : Same hash.body z f.final) (redEq : Same red.body r f.reducer) :
    Physical hash red m u a z r := by
  refine ⟨fun h => blockSame hs hp (first h) (f.firstBlock h),fun h => blockSame hs hp final (f.onlyBlock h),
    fun h => ?_,fun h k => ?_,localSame rp redEq f.reducedBlock,fun k => ?_,?_⟩
  · rw [chainSame hs final]
    exact blockSame hs hp final (f.lastBlock h)
  · rw [chainSame hs final,digestSame out (first h),f.chain h]
  · rw [redEq _ (by omega),digestSame out final,f.digest]
  · refine Eq.trans ?_ f.remainder
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false]
    exact redEq _ (by omega)

def Use.atHash (i : Nat) : Use :=
  if i<4 then .key (Fin.ofNat 4 i)
  else if (i-4)%3=0 then .psi (Fin.ofNat 4 ((i-4)/3)) else .randomness (Fin.ofNat 4 ((i-4)/3))

def Use.atReducer (isBase : Bool) (i : Nat) : Use :=
  if isBase then (if i=0 then .key 1 else .psi (Fin.ofNat 4 (i-1)))
  else if i<3 then .key (if i=0 then 0 else Fin.ofNat 4 (i+1)) else .randomness (Fin.ofNat 4 (i-3))

theorem Use.schedule (u : Use) :
    atHash u.first=u ∧ atHash (u.first+u.two.toNat)=u ∧ atReducer u.isBase u.reducerIndex=u ∧
    u.first+u.two.toNat<16 ∧ u.reducerIndex<(if u.isBase then 5 else 7) := by
  cases u with
  | key j | psi j | randomness j => fin_cases j <;> decide

end Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
