import Proofs.Compiler.Wiring.Copies
import Proofs.Compiler.Witness.Read
import Proofs.Transaction.Balance.Frame

/-! Top-level wires of the Recovery JoinSplit circuit, expressed in
the pin numbering of its actual compiled frame definitions. Each flow uses a
root input or return pin between two packed copy equations. -/
namespace Ironwood.R1CS.Circuit.JoinSplit

/-- First local pin of each contiguous return bus. Arithmetic backends place
these buses at different offsets. The exporter checker validates every pin. -/
structure ReturnPins where
  nk : Nat
  externalIvk : Nat
  internalIvk : Nat
  inputCmx : Nat
  rho : Nat
  inputAmount : Nat
  nf : Nat
  outputCmx : Nat
  outputAmount : Nat

structure RootGroups where
  root : ChipGroup
  keys : ChipGroup
  input : ChipGroup
  output : ChipGroup
  path : ChipGroup
  balance : ChipGroup
  pins : ReturnPins

abbrev BitBus := Nat → BitRef
def groupBus (g : ChipGroup) (instanceIndex firstPin : Nat) : BitBus :=
  fun k => g.pinRef instanceIndex (firstPin+k)
def publicBus (startBit : Nat) : BitBus :=
  fun k => ⟨1+(startBit+k)/64,(startBit+k)%64⟩

structure RootFlow where
  width : Nat
  source : BitBus
  relay : BitBus
  target : BitBus

inductive Connection where
  | key (side : Fin 2) (field : Fin 3)
  | pathCommitment (side : Fin 2)
  | pathRho (side : Fin 2)
  | pathAmount (side : Fin 2)
  | pathAnchor (side : Fin 2)
  | outputRho (side : Fin 2)
  | inputAmount (side : Fin 2)
  | outputAmount (side : Fin 2)
  | net
  deriving DecidableEq

def Connection.inputReturn (j : Fin 2) := 2621 + 1148*j.val
def Connection.outputReturn (j : Fin 2) := 3450 + 1148*j.val

/-- The three shared key fields are nk, external ivk and internal ivk. Each
input returns (cmx, rho, amount, nf), and each output returns (cmx, amount). -/
def Connection.flow (g : RootGroups) : Connection → RootFlow
  | .key j f =>
    let pin := if f.val = 0 then g.pins.nk else if f.val = 1 then g.pins.externalIvk else g.pins.internalIvk
    ⟨255,groupBus g.keys 0 pin,groupBus g.root 0 (1856+255*f.val),groupBus g.input j.val (1+255*f.val)⟩
  | .pathCommitment j =>
    ⟨255,groupBus g.input j.val g.pins.inputCmx,groupBus g.root 0 (inputReturn j),groupBus g.path j.val 1⟩
  | .pathRho j =>
    ⟨255,groupBus g.input j.val g.pins.rho,groupBus g.root 0 (inputReturn j+255),groupBus g.path j.val 256⟩
  | .pathAmount j =>
    ⟨64,groupBus g.input j.val g.pins.inputAmount,groupBus g.root 0 (inputReturn j+510),groupBus g.path j.val 511⟩
  | .pathAnchor j =>
    ⟨256,publicBus 0,groupBus g.root 0 1,groupBus g.path j.val 575⟩
  | .outputRho j =>
    ⟨255,groupBus g.input j.val g.pins.nf,groupBus g.root 0 (inputReturn j+574),groupBus g.output j.val 1⟩
  | .inputAmount j =>
    ⟨64,groupBus g.input j.val g.pins.inputAmount,groupBus g.root 0 (inputReturn j+510),groupBus g.balance 0 (1+64*j.val)⟩
  | .outputAmount j =>
    ⟨64,groupBus g.output j.val g.pins.outputAmount,groupBus g.root 0 (outputReturn j+255),groupBus g.balance 0 (129+64*j.val)⟩
  | .net =>
    ⟨64,publicBus 1280,groupBus g.root 0 1281,groupBus g.balance 0 257⟩

def Connection.all : List Connection :=
  .net :: (List.finRange 2).flatMap fun j =>
    [.pathCommitment j,.pathRho j,.pathAmount j,.pathAnchor j,.outputRho j,.inputAmount j,.outputAmount j] ++
    (List.finRange 3).map (.key j)

private theorem Connection.mem_all (c : Connection) : c ∈ Connection.all := by
  cases c <;> simp [Connection.all] <;> grind

/-- A caller can index its proposed copy certificates in any convenient way.
Soundness checks the physical port and lane for each pair of references. -/
abbrev Copies := BitRef → BitRef → CopyLane

def verifyFlow (C : ChipCircuit) (w : Copies) (flow : RootFlow) : Bool :=
  (List.range flow.width).all fun k =>
    (w (flow.source k) (flow.relay k)).binds C (flow.source k) (flow.relay k) &&
    (w (flow.relay k) (flow.target k)).binds C (flow.relay k) (flow.target k)

def verifyRootFlows (C : ChipCircuit) (w : Copies) (g : RootGroups) : Bool :=
  Connection.all.all fun c => verifyFlow C w (c.flow g)

def BitRefValue {n : Nat} (W : Witness n) (r : BitRef) : Bool := W.bit r.word r.bit

/-- Both physical ports for every bit of each named root connection force
agreement of its endpoints for all satisfying packed witnesses. -/
theorem verifiedFlow_sound {C : ChipCircuit} {w : Copies} {g : RootGroups}
    (checked : verifyRootFlows C w g) {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (c : Connection) {k : Nat} (hk : k < (c.flow g).width) :
    BitRefValue W ((c.flow g).source k) = BitRefValue W ((c.flow g).target k) := by
  have ok := List.all_eq_true.mp checked c c.mem_all
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok k (List.mem_range.mpr hk))
  exact (CopyLane.binds_sound sat a).trans (CopyLane.binds_sound sat b)


private theorem flowWords {C : ChipCircuit} {w : Copies} {g : RootGroups}
    (checked : verifyRootFlows C w g) {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (c : Connection) (lhs rhs : Word)
    (size : (c.flow g).width = 64)
    (left : ∀ k < 64, lhs.getLsbD k = BitRefValue W ((c.flow g).source k))
    (right : ∀ k < 64, rhs.getLsbD k = BitRefValue W ((c.flow g).target k)) : lhs = rhs := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  exact (left k hk).trans ((verifiedFlow_sound checked sat c (size ▸ hk)).trans (right k hk).symm)

private theorem publicNet_bit {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (hpub : 21 < C.publicWords) (k : Nat) (hk : k < 64) :
    (wordAt pub 21).getLsbD k = BitRefValue W (publicBus 1280 k) := by
  have hn : 21 < C.numWords := Nat.lt_of_lt_of_le hpub sat.1.2.1
  have h : wordAt W 21 = wordAt pub 21 := by
    rw [show wordAt pub 21 = pub ⟨21,hpub⟩ from by simp [wordAt,hpub]]
    exact sat.1.2.2.2 ⟨21,hpub⟩
  have div : (1280+k)/64 = 20 := by omega
  have rem : (1280+k)%64 = k := by omega
  simpa [wordAt,hpub,BitRefValue,publicBus,div,rem,Witness.bit,hn] using congrArg (fun v : Word => v.getLsbD k) h.symm

/-- Integer conservation for the values inside the two input and two output
note frames, and the signed net in public word 21 of the full transaction. -/
theorem recoveryValues_balance {C : ChipCircuit} {w : Copies} {g : RootGroups}
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (checked : verifyRootFlows C w g) (balance : checkBalanceBody g.balance.body)
    (hg : g.balance ∈ C.groups.toList) (hi : 0 < g.balance.invocations) (hpub : 21 < C.publicWords)
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W) :
    let old := fun j => balanceInput (g.input.pinVal W j) g.pins.inputAmount
    let fresh := fun j => balanceInput (g.output.pinVal W j) g.pins.outputAmount
    ((old 0).toNat : Int) + (old 1).toNat =
      ((fresh 0).toNat : Int) + (fresh 1).toNat + (wordAt pub 21).toInt := by
  let pins := g.balance.pinVal W 0
  have old (j : Fin 2) : balanceInput (g.input.pinVal W j.val) g.pins.inputAmount =
      balanceInput pins (1+64*j.val) := by
    apply flowWords checked sat (.inputAmount j) _ _ rfl
    · exact balanceInput_bit _ _
    · exact balanceInput_bit _ _
  have fresh (j : Fin 2) : balanceInput (g.output.pinVal W j.val) g.pins.outputAmount =
      balanceInput pins (129+64*j.val) := by
    apply flowWords checked sat (.outputAmount j) _ _ rfl
    · exact balanceInput_bit _ _
    · exact balanceInput_bit _ _
  have net : wordAt pub 21 = balanceInput pins 257 := by
    apply flowWords checked sat .net _ _ rfl
    · exact publicNet_bit sat hpub
    · exact balanceInput_bit _ _
  change ((balanceInput _ _).toNat : Int) + (balanceInput _ _).toNat =
    ((balanceInput _ _).toNat : Int) + (balanceInput _ _).toNat + (wordAt pub 21).toInt
  have h := placedBalance_sound C layout sat hg hi balance
  exact (by rw [show balanceInput (g.input.pinVal W 0) g.pins.inputAmount = balanceInput pins 1 from old 0,
    show balanceInput (g.input.pinVal W 1) g.pins.inputAmount = balanceInput pins 65 from old 1,
    show balanceInput (g.output.pinVal W 0) g.pins.outputAmount = balanceInput pins 129 from fresh 0,
    show balanceInput (g.output.pinVal W 1) g.pins.outputAmount = balanceInput pins 193 from fresh 1,net]; exact h)

end Ironwood.R1CS.Circuit.JoinSplit
