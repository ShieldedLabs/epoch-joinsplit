import Proofs.Hash.Poseidon.Round.Operands

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix RecoveryBlake2 PermutationParent CompiledWitness TransferPrf

def argRef {C s} (r : RoundBatch C s) (j : RoundIndex) (q k : Nat) :=
  let a := (r.frame j).site
  a.group.pinRef a.instanceIndex (1+255*q+k)

def argSource {C s} {r : RoundBatch C s} (b : PermutationBatch r) (j : RoundIndex)
    (f : Feed b.layout j.2) (q k : Nat) :=
  inFrame b.member.group j.1.val (f.operand (r.frame j).site.sparse q) k

structure RoundConnections {C s} {r : RoundBatch C s} (b : PermutationBatch r) (ix : PortIndex) where
  feeds : (i : Fin 64) → Feed b.layout i
  bounded : ∀ i j, SourceBound (64*b.chip.body.usedWords) ((feeds i).source j)
  arguments : ∀ (j : RoundIndex) (q : Fin (inputWordsIn (r.frame j).site.sparse)) (k : Fin 255),
    bound C ix (argRef r j q.val k.val) (argSource b j (feeds j.2) q.val k.val)
  returns : b.returnChecks ix

def RoundConnections.load? {C s} {r : RoundBatch C s} (b : PermutationBatch r) (ix : PortIndex) :
    Option (RoundConnections b ix) := do
  let mut fs : Array ((i : Fin 64) × Feed b.layout i) := #[]
  for i in List.finRange 64 do
    let f ← feed? b.layout i
    fs := fs.push ⟨i,f⟩
  let get (i : Fin 64) : Option (Feed b.layout i) := do
    let f ← fs[i.val]?
    if eqn : f.1=i then return eqn ▸ f.2 else none
  if all : (List.finRange 64).all (fun i => (get i).isSome) then
    let feeds := fun i => (get i).get (List.all_eq_true.mp all i (List.mem_finRange _))
    if range : ∀ i j, SourceBound (64*b.chip.body.usedWords) ((feeds i).source j) then
      if ck : roundOrder.all (fun j =>
          (List.finRange (inputWordsIn (r.frame j).site.sparse)).all (fun q =>
            (List.finRange 255).all (fun k => bound C ix (argRef r j q.val k.val) (argSource b j (feeds j.2) q.val k.val)))) &&
          b.returnChecks ix then
        have args := (Bool.and_eq_true_iff.mp ck).1
        have outs := (Bool.and_eq_true_iff.mp ck).2
        return ⟨feeds,range,fun j q k => List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp args j (roundCoverage _))
          q (List.mem_finRange _)) k (List.mem_finRange _),outs⟩
  none

def RoundConnections.ArgCopies {C s} {r : RoundBatch C s} {b : PermutationBatch r} {ix}
    (conn : RoundConnections b ix) (W : Witness C.numWords) :=
  ∀ (j : RoundIndex) (q : Fin (inputWordsIn (r.frame j).site.sparse)) (k : Fin 255),
    Path.ZeroLane W (ix (equation (argRef r j q.val k.val) (argSource b j (conn.feeds j.2) q.val k.val)))

/-- The installed witnesses zero all the actual round operands and returns.
The common state, transformed constant words and four default sparse matrix
coefficients are all derived from the independent canonical input vector. -/
theorem RoundConnections.copies {C s} {r : RoundBatch C s} {b : PermutationBatch r} {ix xy W}
    (conn : RoundConnections b ix) (unit : W.bit 0 0=true) (rounds : r.Installed xy W) (parents : b.Installed xy W) :
    conn.ArgCopies W ∧ b.ReturnCopies ix W := by
  refine ⟨fun j q k => ?_,parents.returns rounds conn.returns⟩
  obtain ⟨z,frame,agree⟩ := parents.registers j.1
  have cap : ∀ p≤64*b.chip.body.usedWords,b.member.group.pinVal W j.1.val p=z p := by simpa only [b.body] using agree
  let source := (conn.feeds j.2).operand (r.frame j).site.sparse q.val
  have read := (conn.feeds j.2).operandRead frame cap (conn.bounded _) _ q
  have bit := inputEval W unit b.member.group j.1.val source k
  apply NoteParent.copied (conn.arguments j q k)
  exact (rounds.argBit j q k).trans ((congrArg (fun n : Nat => n.testBit k.val) read.symm).trans bit.symm)

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
