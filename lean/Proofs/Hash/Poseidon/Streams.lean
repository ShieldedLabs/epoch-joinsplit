import Proofs.Hash.Poseidon.Arithmetic.Writer
import Proofs.Hash.Poseidon.NullifierCopies

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open PackedAdder Matrix PermutationParent CompiledWitness

abbrev Inputs := Fin 2 → F×F

/-- One straight-line program in a round or in a permutation parent. The
compiled parent owns every register operand and return in this stream. -/
structure OpStream {C s} {r : RoundBatch C s} (b : PermutationBatch r) where
  group : ChipGroup
  inv : Nat
  member : group∈C.groups.toList
  active : inv<group.invocations
  ops : List Op
  beginAt : Cursor
  arguments : Inputs → Array F
  trace : ∀ {xy W}, r.Installed xy W → b.Installed xy W → ∃ z,
    CallTrace z ops beginAt (arguments xy) ∧ ∀ p≤64*group.body.usedWords, group.pinVal W inv p=z p

def roundStream? {C s} {r : RoundBatch C s} (b : PermutationBatch r) (j : RoundIndex) : Option (OpStream b) := do
  let a := r.frame j
  match ce : a.code with
  | none => none
  | some p =>
   if hs : p.inputs=inputWordsIn a.site.sparse then
    return ⟨a.site.group,a.site.instanceIndex,a.member,a.active,p.ops,Cursor.begin p.inputs,
      fun xy => ordinaryArgs (s.round j.2) (roundInput s xy j) a.site.sparse,by
        intro xy W rounds _
        obtain ⟨z,ok,keep⟩ := rounds.registers j
        have rem := ok.2
        change (match a.code with
          | none => True | some p => Matches z p.finish.regs (run p.ops (ordinaryArgs (s.round j.2) (roundInput s xy j) a.site.sparse))) at rem
        rw [ce] at rem
        exact ⟨z,callTrace _ _ _ (by simp only [Cursor.begin,Array.size_map,Array.size_range,argsLength,hs]) rem,keep⟩⟩
   else none

def basisStream {C s} {r : RoundBatch C s} (b : PermutationBatch r) {i gate} (side : Fin 2)
    (conv : Change b.chip s r.offsets i gate)
    (get : ∀ {x y w}, Frame b.layout x y w → conv.Correct x y w) : OpStream b :=
  ⟨b.member.group,side.val,b.member.member,side.isLt.trans_le b.active,changeOps conv.b,changePins (r.offsets i.castSucc) gate conv.child,
    fun xy => original (afterRound s (xy side).1 (xy side).2 i.castSucc),by
      intro xy W _ parents
      obtain ⟨z,frame,keep⟩ := parents.registers side
      exact ⟨z,callTrace _ _ _ rfl (get frame).registers,keep⟩⟩

def streams {C s} {r : RoundBatch C s} (b : PermutationBatch r) : Array (OpStream b) := Id.run do
  let mut result := (roundOrder.filterMap (roundStream? b)).toArray
  match he : b.layout.changes with
  | .identity => pure ()
  | .pair early late _ =>
    for side in List.finRange 2 do
      result := result.push (basisStream b side early (fun frame => by have h:=frame.changes;rw [he] at h;exact h.1))
      result := result.push (basisStream b side late (fun frame => by have h:=frame.changes;rw [he] at h;exact h.2))
  return result

structure Selected (ops : List Op) (start : Cursor) where
  op : Op
  cur : Cursor
  fields : Array F → Nat → F
  proof : ∀ {w vs}, CallTrace w ops start vs → OperationWords op cur (fields vs) w

def selectOp (target : Nat) : (ops : List Op) → (cur : Cursor) → Option (Selected ops cur)
  | [],_ => none
  | o::os,cur => do
    if found : cur.pin=target ∧ o.isAddition=false ∧ o.indices.all (·<cur.regs.size) then
      return ⟨o,cur,fun vs => o.operandValue vs,fun tr => operationWords o cur _ found.2.1 found.2.2 tr.1 tr.2.1⟩
    let following ← selectOp target os (cur.next o)
    return ⟨following.op,following.cur,fun vs => following.fields (vs++o.eval vs),fun tr => following.proof tr.2.2⟩

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
