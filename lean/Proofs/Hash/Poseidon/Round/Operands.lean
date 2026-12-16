import Proofs.Hash.Poseidon.Parent.Feeds

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix PackedAdder PointFrame Reduction PermutationParent RecoveryBlake2
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

theorem argsLength (round : Round) (v : V) (sparse : Bool) :
    (ordinaryArgs round v sparse).size=inputWordsIn sparse := by cases sparse <;> rfl

theorem argsFirst (round : Round) (v : V) (sparse : Bool) (i : Fin 3) :
    (ordinaryArgs round v sparse)[i.val]! = v i := by cases sparse <;> fin_cases i <;> rfl

theorem argsConstant (round : Round) (v : V) (sparse : Bool) (i : Nat) (lo : 3 ≤ i) (hi : i < inputWordsIn sparse) :
    (ordinaryArgs round v sparse)[i]! = (ordinaryArgs round 0 sparse)[i]! := by
  cases sparse with
  | false =>
    change i<6 at hi
    have choices : i=3 ∨ i=4 ∨ i=5 := by omega
    rcases choices with rfl|rfl|rfl <;> rfl
  | true =>
    change i<10 at hi
    have choices : i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ordinaryArgs,arguments]

theorem RoundBatch.Installed.argBit {C s} {r : RoundBatch C s} {xy W} (installed : r.Installed xy W)
    (j : RoundIndex) (q : Fin (inputWordsIn (r.frame j).site.sparse)) (k : Fin 255) :
    let a := (r.frame j).site
    a.group.pinVal W a.instanceIndex (1+255*q.val+k.val)=
      (ordinaryArgs (s.round j.2) (roundInput s xy j) a.sparse)[q.val]!.val.testBit k.val := by
  let a := (r.frame j).site
  obtain ⟨z,ok,keep⟩ := installed.registers j
  have bounds := (r.frame j).bounds
  simp only [roundBounds,Bool.and_eq_true,decide_eq_true_eq] at bounds
  have le : 255*inputWordsIn a.sparse≤64*a.group.body.usedWords := bounds.1.2
  have valid : 1+255*q.val+k.val≤64*a.group.body.usedWords := by have hq : q.val < inputWordsIn a.sparse := q.isLt;have := k.isLt;omega
  have word := ok.1.inputs q.val (by rw [argsLength];exact q.isLt)
  exact (keep _ valid).trans (readBit (a:=(ordinaryArgs (s.round j.2) (roundInput s xy j) a.sparse)[q.val]!) word k.isLt)

def PermutationParent.Feed.operand {d s atPin i} {l : Layout d s atPin} (f : Feed l i) (sparse : Bool) (q : Nat) : Source :=
  if h : q<3 then f.source ⟨q,h⟩ else .literal ((ordinaryArgs (s.round i) 0 sparse)[q]!)

theorem PermutationParent.Feed.operandRead {d s atPin i x y} {w z : Nat → Bool} {l : Layout d s atPin} (f : Feed l i) (frame : Frame l x y w)
    (keep : ∀ p≤64*d.body.usedWords,z p=w p) (bound : ∀ j, SourceBound (64*d.body.usedWords) (f.source j))
    (sparse : Bool) (q : Fin (inputWordsIn sparse)) :
    (f.operand sparse q.val).read z=(ordinaryArgs (s.round i) (entering s x y i) sparse)[q.val]!.val := by
  by_cases small : q.val<3
  · let j : Fin 3 := ⟨q.val,small⟩
    have read := f.read frame keep j (bound j)
    have eqn := argsFirst (s.round i) (entering s x y i) sparse j
    simpa only [Feed.operand,dite_eq_left small] using read.trans (congrArg ZMod.val eqn.symm)
  · simp only [Feed.operand,dite_eq_right small,Source.read,argsConstant _ _ _ _ (Nat.le_of_not_lt small) q.isLt]

theorem inputEval {n} (W : Witness n) (unit : W.bit 0 0=true) (g : ChipGroup) (inv : Nat) (src : Source)
    (j : Fin 255) : eval W (inFrame g inv src j.val)=(src.read (g.pinVal W inv)).testBit j.val := by
  cases src with
  | literal f => exact evalConstOfUnit unit _
  | pin p =>
    simp only [inFrame,wire,eval,Bool.xor_false,Source.read,natAt,Canonical.value,BitVec.testBit_toNat,
      decode_bit _ _ j.isLt,consecutive,parity,ChipGroup.pinVal]

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
