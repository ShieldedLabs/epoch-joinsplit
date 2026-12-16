import Proofs.Curve.VariableBase.Operands

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PointFrame PositionalPorts PoseidonProof RecoveryJoinSplit RecoveryBlake2 CompiledWitness
open RecoveryJoinSplit.PallasGroup (G forget lift forget_add)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] Orchard.parameters keys Point.scale

def CoordsPin (c : Coords) (k : Nat) := if k<255 then c.x+k else c.y+(k-255)

theorem readPair {c : Coords} {w p} (h : c.Holds w p) (k : Fin 510) :
    w (CoordsPin c k.val)=coordBit (coordinates (forget p)) k := by
  unfold CoordsPin coordBit
  split
  · exact readBit h.1 (by assumption)
  · exact readBit h.2 (by omega)

def argPin (j k : Nat) :=
  let s := sources j
  if k<510 then CoordsPin s.1 k else if k<1020 then CoordsPin s.2.1 (k-510) else s.2.2+(k-1020)

theorem argBit {z j args} (ok : Operands z j args) {C} {g : AdditionGroups C} {v}
    (child : AdditionPortValues g (forget args.1) (forget args.2) v) (k : Fin 1275) :
    v (1+k.val)=z (argPin j k.val) := by
  simp only [argPin]
  split
  · exact (child.left ⟨k.val,by assumption⟩).trans (readPair ok.1 _).symm
  split
  · rw [show 1+k.val=511+(k.val-510) by omega]
    exact (child.right ⟨k.val-510,by omega⟩).trans (readPair ok.2.1 _).symm
  · rw [show 1+k.val=1021+(k.val-1020) by omega]
    exact (child.squareX ⟨k.val-1020,by omega⟩).trans (readBit ok.2.2.1 (by omega)).symm

def Sums.inputs {C a} (_b : @Sums C a) (u : Fin 26) (k : Fin 1275) :=
  wire a.caller.group (owner u).val (argPin (item u) k.val)

def Sums.inputLane {C a} (b : @Sums C a) (u : Fin 26) (k : Fin 1275) :=
  a.ops.ix (equation (b.net.groups.parent.member.group.pinRef (b.inv (u,0)) (1+k.val)) (b.inputs u k))

def Sums.returnLane {C a} (b : @Sums C a) (u : Fin 26) (k : Fin 510) :=
  a.ops.ix (equation (a.caller.group.pinRef (owner u).val (addressPin (item u)+k.val))
    (wire b.net.groups.parent.member.group (b.inv (u,0)) (b.net.groups.parent.t.outPin+k.val)))

def Sums.checkArgs {C a} (b : @Sums C a) := selections a.caller.group.body &&
  (List.finRange 26).all fun u =>
    decide (addressPin (item u)+509≤64*a.caller.group.body.usedWords) &&
    (List.finRange 1275).all fun k =>
      decide (argPin (item u) k.val≤64*a.caller.group.body.usedWords) &&
      bound C a.ops.ix (b.net.groups.parent.member.group.pinRef (b.inv (u,0)) (1+k.val)) (b.inputs u k)

theorem Sums.Placed.ports {C a} {b : @Sums C a} {s t} {valid : transferRules Orchard.parameters s t} {W}
    (h : b.Placed valid W) (ok : b.checkArgs) (u : Fin 26) :
    (∀ k, Path.ZeroLane W (b.inputLane u k)) ∧ (∀ k, Path.ZeroLane W (b.returnLane u k)) := by
  obtain ⟨raw,r,p,adds⟩ := h
  obtain ⟨mux,all⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨space,wires⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp all u (List.mem_finRange _))
  have res := of_decide_eq_true space
  have src := (r (owner u)).operands mux (item u) (Nat.mod_lt _ (by decide))
  constructor
  · intro k
    obtain ⟨size,port⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp wires k (List.mem_finRange _))
    have eqn := (argBit src (adds.ports u) k).trans (p (owner u,.caller) _ (of_decide_eq_true size)).symm
    apply NoteParent.copied port
    simpa only [inputs,wire,eval,Bool.xor_false] using! eqn
  · intro k
    have ret := (adds.ports u).result k
    rw [←forget_add] at ret
    have eqn := (p (owner u,.caller) (addressPin (item u)+k.val)
      (show _≤64*a.caller.group.body.usedWords by omega)).trans ((src.2.2.2 k).trans ret.symm)
    apply NoteParent.copied (b.wired u k)
    simpa only [wire,eval,Bool.xor_false] using! eqn

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
