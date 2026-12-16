import Proofs.Transaction.Root.FlowValues

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit PoseidonProof TransferPrf

def keyPin (p : ReturnPins) (f : Fin 3) := if f.val=0 then p.nk else if f.val=1 then p.externalIvk else p.internalIvk

def rootABI (g : RootGroups) (keyDef : ChipDef) :=
  decide (g.pins.rho=4161 ∧ g.pins.inputAmount=4097 ∧ g.pins.outputAmount=6657) &&
    (List.finRange 3).all fun f => (List.finRange 255).all fun k =>
      keyDef.output[255*(1+f.val)+k.val]? == some #[keyPin g.pins f+k.val]

theorem zeroPair {C : ChipCircuit} (W : Witness C.numWords) {lane : CopyLane} {a b : BitRef}
    (bound : lane.binds C a b) (agree : BitRefValue W a=BitRefValue W b) : Path.ZeroLane W lane := by
  obtain ⟨inside,pair⟩ := Bool.and_eq_true_iff.mp bound
  refine ⟨of_decide_eq_true inside,?_⟩
  rcases Bool.or_eq_true_iff.mp pair with ab|ba
  · rw [beq_iff_eq.mp ab]
    change ((false ^^ BitRefValue W a) ^^ BitRefValue W b)=false
    simp [agree]
  · rw [beq_iff_eq.mp ba]
    change ((false ^^ BitRefValue W b) ^^ BitRefValue W a)=false
    simp [agree]

def Agreement {n} (W : Witness n) (f : RootFlow) (k : Nat) :=
  BitRefValue W (f.source k)=BitRefValue W (f.relay k) ∧ BitRefValue W (f.relay k)=BitRefValue W (f.target k)

attribute [local irreducible] Orchard.parameters openNote keys openInput Statement.encode outputCommitment

theorem valueAgreement {C : ChipCircuit} {g : RootGroups} {hash ports constants} {path : Path.CertifiedPaths C g hash ports constants}
    {prf note nd kd cm l ix s t W} (frames : KeyParent.Combined path prf note g.keys nd kd cm l ix s t W)
    (placed : Placed g s t W) (opening : transferRules Orchard.parameters s t) (abi : rootABI g kd) (c : Connection) (k : Nat)
    (hk : k<(c.flow g).width) : Agreement W (c.flow g) k := by
  obtain ⟨basic,keyBuses⟩ := Bool.and_eq_true_iff.mp abi
  obtain ⟨rhoAt,inAt,outAt⟩ := of_decide_eq_true basic
  have pv (j : Fin 2) : Path.PathValues (g.path.pinVal W j.val) (RootWitness.opened t j).cmx (t.inputs j) s.anchor := by
    rw [←path.pathGroup]
    exact frames.rest.membership.data j
  have balance (pos : Nat) (v : BitVec 64) (word : balanceInput (g.balance.pinVal W 0) pos=v) (n : Fin 64) :
      g.balance.pinVal W 0 (pos+n.val)=v.getLsbD n.val :=
    (balanceInput_bit _ _ _ n.isLt).symm.trans (congrArg (fun x : BitVec 64 => x.getLsbD n.val) word)
  have dataIn := placed.rootFields.input
  have dataOut := placed.rootFields.output
  cases c with
  | key j f =>
    change k<255 at hk
    let bit : Fin 255 := ⟨k,hk⟩
    have pin := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp keyBuses f (List.mem_finRange f)) bit (List.mem_finRange bit))
    have src := frames.keyFrame.result (Fin.ofNat 4 (1+f.val)) bit
    have small : 1+f.val<4 := by omega
    simp only [Fin.val_ofNat,Nat.mod_eq_of_lt small,pin,Option.getD_some] at src
    simp only [PackedAdder.parity,Bool.xor_false] at src
    exact ⟨src.trans (keyRelay placed.rootFields f bit).symm,(keyRelay placed.rootFields f bit).trans
      (keyInput (placed.inputs j) f bit).symm⟩
  | pathCommitment j =>
    change k<255 at hk
    have src := inputCommitment (g:=g) (placed.inputs j) ⟨k,hk⟩
    have relay := dataIn j k (by omega)
    rw [RootWitness.inputBits,ite_eq_left hk] at relay
    exact ⟨src.trans relay.symm,relay.trans ((pv j).cm ⟨k,hk⟩).symm⟩
  | pathRho j =>
    change k<255 at hk
    have src : g.input.pinVal W j.val (g.pins.rho+k)=(t.inputs j).rho.val.testBit k := rhoAt ▸ placed.inputs j 5 k (by change k<256;omega)
    have relay := dataIn j (255+k) (by omega)
    simp only [RootWitness.inputBits,ite_eq_right (by omega : ¬255+k<255),ite_eq_left (by omega : 255+k<510),
      Nat.add_sub_cancel_left,←Nat.add_assoc] at relay
    exact ⟨src.trans relay.symm,relay.trans ((pv j).rho ⟨k,hk⟩).symm⟩
  | pathAmount j | inputAmount j =>
    change k<64 at hk
    have src : g.input.pinVal W j.val (g.pins.inputAmount+k)=(t.inputs j).value.getLsbD k := inAt ▸ placed.inputs j 4 k hk
    have relay := dataIn j (510+k) (by omega)
    simp only [RootWitness.inputBits,ite_eq_right (by omega : ¬510+k<255),ite_eq_right (by omega : ¬510+k<510),
      ite_eq_left (by omega : 510+k<574),Nat.add_sub_cancel_left,←Nat.add_assoc] at relay
    refine ⟨src.trans relay.symm,relay.trans (Eq.symm ?_)⟩
    first | exact (pv j).amount ⟨k,hk⟩ | exact balance _ _ (frames.rest.amounts j).1 ⟨k,hk⟩
  | pathAnchor j =>
    change k<256 at hk
    have src := prefixValue frames.rest.publicBytes 0 k (by omega)
    have relay := placed.rootFields.publicBit k (by omega)
    simp only [Nat.zero_add] at src
    exact ⟨src.trans relay.symm,(relay.trans (anchorBit s hk)).trans ((pv j).root ⟨k,hk⟩).symm⟩
  | outputRho j =>
    change k<255 at hk
    have src := placed.inputs j 9 k hk
    have dst := placed.outputs j 0 k hk
    have nf : s.nullifier j=(RootWitness.opened t j).nf := (opening.2.2 j).2.2.2.1
    change g.output.pinVal W j.val (1+k)=(s.nullifier j).val.testBit k at dst
    rw [nf] at dst
    have relay := dataIn j (574+k) (by omega)
    simp only [RootWitness.inputBits,ite_eq_right (by omega : ¬574+k<255),ite_eq_right (by omega : ¬574+k<510),
      ite_eq_right (by omega : ¬574+k<574),Nat.add_sub_cancel_left,←Nat.add_assoc] at relay
    exact ⟨src.trans relay.symm,relay.trans dst.symm⟩
  | outputAmount j =>
    change k<64 at hk
    have src : g.output.pinVal W j.val (g.pins.outputAmount+k)=(t.outputs j).value.getLsbD k := outAt ▸ placed.outputs j 4 k hk
    have relay := dataOut j (255+k) (by omega)
    simp only [RootWitness.outputBits,ite_eq_right (by omega : ¬255+k<255),Nat.add_sub_cancel_left,←Nat.add_assoc] at relay
    exact ⟨src.trans relay.symm,relay.trans (balance _ _ (frames.rest.amounts j).2 ⟨k,hk⟩).symm⟩
  | net =>
    change k<64 at hk
    have src := prefixValue frames.rest.publicBytes 1280 k (by omega)
    have relay := placed.rootFields.publicBit (1280+k) (by omega)
    rw [←Nat.add_assoc] at relay
    exact ⟨src.trans relay.symm,((relay.trans (netBit s hk)).trans (balance _ _ frames.rest.net ⟨k,hk⟩).symm)⟩

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
