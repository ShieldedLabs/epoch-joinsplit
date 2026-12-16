import Proofs.Hash.Poseidon.Streams

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryBlake2 PackedAdder PointFrame PermutationParent CompiledWitness

structure ArithmeticJob {C s} {r : RoundBatch C s} (b : PermutationBatch r) where
  stream : OpStream b
  selected : Selected stream.ops stream.beginAt
  writer : ArithmeticWriter C selected.op.kind
  inv : Nat
  active : inv<writer.member.group.invocations

def ArithmeticJob.fields {C s} {r : RoundBatch C s} {b : PermutationBatch r} (a : ArithmeticJob b) (xy : Inputs) :=
  a.selected.fields (a.stream.arguments xy)

def ArithmeticJob.args {C s} {r : RoundBatch C s} {b : PermutationBatch r} (a : ArithmeticJob b) (q k : Nat) :=
  let target := a.writer.member.group.pinRef a.inv (operandPin q+k)
  let src := inFrame a.stream.group a.stream.inv (a.selected.op.source a.selected.cur q) k
  (target,src)

def ArithmeticJob.outs {C s} {r : RoundBatch C s} {b : PermutationBatch r} (a : ArithmeticJob b) (q k : Nat) :=
  let target := a.stream.group.pinRef a.stream.inv (a.selected.cur.pin+255*q+k)
  let src := (a.writer.chip.output[255*q+k]?.getD #[]).toList.map (a.writer.member.group.pinRef a.inv)
  (target,src)

def ArithmeticJob.check {C s} {r : RoundBatch C s} {b : PermutationBatch r} (a : ArithmeticJob b) (ix : PortIndex) :=
  let op := a.selected.op
  let child := a.writer.member.group.body
  let limit := 64*a.stream.group.body.usedWords
  child.checkPinBounds && decide (255*op.kind.inputs≤64*child.usedWords) &&
    a.writer.chip.output.all (fun pins => pins.all (fun p => decide (p≤64*child.usedWords))) &&
    decide (a.selected.cur.pin+255*op.kind.outputs≤limit+1) &&
    (List.finRange op.kind.inputs).all (fun q => SourceBound limit (op.source a.selected.cur q.val) &&
      (List.finRange 255).all (fun k => let v := a.args q.val k.val; bound C ix v.1 v.2)) &&
    (List.finRange op.kind.outputs).all (fun q => (List.finRange 255).all fun k =>
      let v := a.outs q.val k.val; bound C ix v.1 v.2)

structure ArithmeticFamilies (C : ChipCircuit) where
  mul : ArithmeticWriter C .mul
  square : ArithmeticWriter C .square
  mds : Option (MatrixWriter C)

def ArithmeticFamilies.get? {C} (f : ArithmeticFamilies C) : (k : Arithmetic) → Option (ArithmeticWriter C k)
  | .mul => some f.mul
  | .square => some f.square
  | .matrix m => do
    let g ← f.mds
    if eqn : g.mix=m then return eqn ▸ g.writer else none

def makeJob {C s} {r : RoundBatch C s} {b : PermutationBatch r} (all : Array (OpStream b))
    (families : ArithmeticFamilies C) (use : ChildUse) : Option (ArithmeticJob b) :=
  all.findSome? fun stream => do
    guard (stream.group.wordBase==use.parent.wordBase && stream.inv==use.parentIndex)
    let selected ← selectOp use.site.retPin stream.ops stream.beginAt
    let writer ← families.get? selected.op.kind
    guard (selected.cur.pin==use.site.retPin && selected.op.name==use.site.callee &&
      writer.member.group.wordBase==use.child.wordBase)
    if active : use.childIndex<writer.member.group.invocations then return ⟨stream,selected,writer,use.childIndex,active⟩ else none

def ArithmeticJob.Copies {C s} {r : RoundBatch C s} {b : PermutationBatch r} (a : ArithmeticJob b) (ix : PortIndex) (W : Witness C.numWords) :=
  (∀ (q : Fin a.selected.op.kind.inputs) (k : Fin 255), let (dst,src) := a.args q.val k.val
    Path.ZeroLane W (ix (equation dst src))) ∧
  (∀ (q : Fin a.selected.op.kind.outputs) (k : Fin 255), let (dst,src) := a.outs q.val k.val
    Path.ZeroLane W (ix (equation dst src)))

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
