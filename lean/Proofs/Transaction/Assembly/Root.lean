import Proofs.Transaction.Assembly.OpeningTransport
import Proofs.Transaction.Assembly.Placement

namespace Ironwood.R1CS.Circuit.JoinSplit.Tuned
open CompiledWitness TransferInputs RecoveryJoinSplit

/-- The unused authorization-coordinate return and the last 256 public bits
are still physical copy equations. Check all public pins, including SigHash. -/
def extra (C : ChipCircuit) (g : RootGroups) (kd : ChipDef) (ix : Copies) (ak : Nat) :=
  (List.range 1600).all (fun k => (ix (publicBus 0 k) (groupBus g.root 0 1 k)).binds C
    (publicBus 0 k) (groupBus g.root 0 1 k)) &&
  (List.range 255).all fun k => kd.output[k]? == some #[ak+k] &&
    (ix (groupBus g.keys 0 ak k) (groupBus g.root 0 1601 k)).binds C
      (groupBus g.keys 0 ak k) (groupBus g.root 0 1601 k)

structure Root {C : ChipCircuit} (g : RootGroups) (ix : Copies) (ak : Nat) (s : Statement)
    (t : Transfer) (W : Witness C.numWords) : Prop where
  decoded : TransferProof.decode g s.encode W = some (s,t)
  transaction : g.root.body.LocalHolds (g.root.pinVal W 0)
  balance : g.balance.body.LocalHolds (g.balance.pinVal W 0)
  inputs : ∀ j : Fin 2, g.input.body.LocalHolds (g.input.pinVal W j.val)
  outputs : ∀ j : Fin 2, g.output.body.LocalHolds (g.output.pinVal W j.val)
  amounts : ∀ j : Fin 2, balanceInput (g.balance.pinVal W 0) (1+64*j.val)=(t.inputs j).value ∧
    balanceInput (g.balance.pinVal W 0) (129+64*j.val)=(t.outputs j).value
  net : balanceInput (g.balance.pinVal W 0) 257=s.net
  named : RootCopies g ix W
  publicPins : ∀ k<1600, Path.ZeroLane W (ix (publicBus 0 k) (groupBus g.root 0 1 k))
  authorization : ∀ k<255, Path.ZeroLane W (ix (groupBus g.keys 0 ak k) (groupBus g.root 0 1601 k))

attribute [local irreducible] keys Orchard.parameters Statement.encode

theorem rootOfOpening {C : ChipCircuit} {g : RootGroups} {hash ports constants}
    {path : Path.CertifiedPaths C g hash ports constants} {prf note nd kd cm l idx ix calls ak s t W}
    (check : extra C g kd ix ak)
    (op : OpeningWitness path prf note nd kd cm l idx ix calls s t W) : Root g ix ak s t W := by
  obtain ⟨pub,auth⟩ := Bool.and_eq_true_iff.mp check
  refine ⟨op.2.2.2.1,op.2.1.rootHolds,op.1.rest.balance,fun j => (op.2.2.1.inputs j).1,
    fun j => (op.2.2.1.outputs j).1,op.1.rest.amounts,op.1.rest.net,op.2.2.2.2.1,?_,?_⟩
  · intro k hk
    apply zeroPair W (List.all_eq_true.mp pub k (List.mem_range.mpr hk))
    have src := prefixValue op.1.rest.publicBytes 0 k (by omega)
    rw [Nat.zero_add] at src
    exact src.trans (op.2.1.rootFields.publicBit k hk).symm
  · intro k hk
    obtain ⟨out,wire⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp auth k (List.mem_range.mpr hk))
    apply zeroPair W wire
    have src := op.1.keyFrame.result 0 ⟨k,hk⟩
    simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_add,beq_iff_eq.mp out,Option.getD_some,
      PackedAdder.parity,Bool.xor_false] at src
    have dst := op.2.1.rootFields 1 k (by change k<1020; omega)
    change g.root.pinVal W 0 (1601+k) =
      (KeyParent.keyWord _ (Fin.ofNat 4 (k/255))).val.testBit (k%255) at dst
    rw [Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk] at dst
    exact src.trans dst.symm

end Ironwood.R1CS.Circuit.JoinSplit.Tuned
