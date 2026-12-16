import Proofs.Transaction.Prf.Assembly

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
open RecoveryJoinSplit RecoveryBlake2 PoseidonProof CompiledWitness

/-- A representation-independent way to add another frame to a partial
assignment. Equality is needed only for the active local pins in groups
whose obligations have already been established. -/
def Preserved {C : ChipCircuit} (W U : Witness C.numWords) (g : ChipGroup) :=
  ∀ i<g.invocations, Same g.body (g.pinVal U i) (g.pinVal W i)

theorem Placed.transport {C g s t W U} (old : @Placed C g s t W) (one : W.bit 0 0=true)
    (ck : Checked g) (hash : Preserved W U g.hash.group) (reducer : ∀ b, Preserved W U (g.reducer b).group) :
    Placed g s t U := by
  intro u
  let p := old u
  let first := g.hash.group.pinVal W u.first
  let last := g.hash.group.pinVal W (u.first+u.two.toNat)
  let r := (g.reducer u.isBase).group.pinVal W u.reducerIndex
  let f : Frames g.compression (g.reduceDef u.isBase) (material s t u) u :=
    ⟨first,last,r,one,one,one,p.firstBlock,p.onlyBlock,p.lastBlock,p.chain,p.reducedBlock,p.digest,p.remainder⟩
  have within := u.schedule
  apply f.physical ck.space ck.bounded ck.output (ck.reduceSpace _) (ck.reduceBound _)
  · intro _
    exact hash _ (by have := within.2.2.2.1;have := ck.count;omega)
  · exact hash _ (within.2.2.2.1.trans_le ck.count)
  · exact reducer _ _ (within.2.2.2.2.trans_le (ck.reduceCount _))

theorem Joint.transport {C prf g hash ports constants path s t W U}
    (v : @Joint C g hash ports constants prf path s t W)
    (prefixOK : C.toInstance.PublicHolds (Public.packFor path.size s.encode) U)
    (pc : Checked prf) (hp : Preserved W U prf.hash.group)
    (rp : ∀ b, Preserved W U (prf.reducer b).group)
    (parents : Preserved W U path.placement.path) (children : Preserved W U path.placement.hash)
    (bal : Preserved W U g.balance) (act : 0<g.balance.invocations) (space : 320≤64*g.balance.body.usedWords)
    (bounded : g.balance.body.checkPinBounds) : Joint prf path s t U := by
  have same := bal 0 act
  have value (a : Nat) (fits : a+63≤320) : balanceInput (g.balance.pinVal U 0) a=balanceInput (g.balance.pinVal W 0) a := by
    apply BitVec.eq_of_getLsbD_eq;intro i hi
    rw [balanceInput_bit _ _ _ hi,balanceInput_bit _ _ _ hi]
    exact same _ (by omega)
  refine ⟨prefixOK,v.membership.transport ?_ ?_,?_,fun i => ⟨(value _ (by omega)).trans (v.amounts i).1,
    (value _ (by omega)).trans (v.amounts i).2⟩,(value _ (by decide)).trans v.net,
    v.expansions.transport v.publicBytes.2.2.1 pc hp rp⟩
  · intro side;exact parents _ (by have := path.placement.pathCount;omega)
  · intro side j;exact children _ (by dsimp [Path.hashInvocation];have := path.placement.hashCount;omega)
  · intro e
    rw [localEq bounded same .a,localEq bounded same .b,localEq bounded same .c]
    exact v.balance e

end Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
