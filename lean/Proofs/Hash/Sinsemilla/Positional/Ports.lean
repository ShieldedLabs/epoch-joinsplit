import Proofs.Hash.Sinsemilla.Positional.Fold
import Proofs.Hash.Poseidon.ChildPorts

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
open RecoveryBlake2 PoseidonProof PackedAdder

/-- The key hash reads the 255-bit ak and nk buses. The note hash reads
831 consecutive field, amount and rho bits, then the 255-bit psi. -/
inductive Message where
  | keys (ak nk : Nat)
  | note (psi : Nat)

def Message.width : Message → Nat | .keys .. => 510 | .note _ => 1086

def Message.pin (m : Message) (i : Nat) : Nat := match m with
  | .keys ak nk => if i < 255 then ak+i else nk+(i-255)
  | .note psi => if i < 831 then 1+i else psi+(i-831)

def Message.bit (m : Message) (w : Nat → Bool) (i : Nat) : Bool :=
  if i < m.width then w (m.pin i) else false

def Message.bits (m : Message) (w : Nat → Bool) := (List.range m.width).map (m.bit w)

theorem chunkBit (m : Message) (w : Nat → Bool) (j k : Nat) (hk : k<10) :
    ((((m.bits w).drop (10*j)).take 10)[k]?).getD false = m.bit w (10*j+k) := by
  simp only [List.getElem?_take,List.getElem?_drop,ite_eq_left hk,Message.bits,List.getElem?_map]
  by_cases h : 10*j+k < m.width
  · rw [List.getElem?_range h]; rfl
  · simp [Message.bit,h]

def chord (C : ChipCircuit) (ix : PortIndex) (acc entry : Nat) (a : ChildUse) : Bool :=
  a.check C ix && a.site.args.size == 1020 && a.site.retBits == 510 &&
  (List.range 510).all (fun k => a.source k == wire a.parent a.parentIndex (acc+k) &&
    a.source (510+k) == wire a.parent a.parentIndex (entry+k))

theorem chordInputs {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {ix acc entry a} (ok : chord C ix acc entry a) (k : Fin 510) :
    a.child.pinVal W a.childIndex (1+k.val) = a.parent.pinVal W a.parentIndex (acc+k.val) ∧
    a.child.pinVal W a.childIndex (511+k.val) = a.parent.pinVal W a.parentIndex (entry+k.val) := by
  simp only [chord,Bool.and_eq_true,beq_iff_eq,and_assoc,List.all_eq_true,List.mem_range] at ok
  obtain ⟨wires,size,_,src⟩ := ok
  have lhs := arithmeticInput sat wires (i := k.val) (by have := k.isLt; omega)
  have rhs := arithmeticInput sat wires (i := 510+k.val) (by have := k.isLt; omega)
  rw [(src _ k.isLt).1] at lhs
  rw [(src _ k.isLt).2] at rhs
  simpa only [wire,eval,ChipGroup.pinVal,Bool.xor_false,← Nat.add_assoc] using And.intro lhs rhs

def Message.count : Message → Nat | .keys .. => 51 | .note _ => 109
def Message.domain : Message → Fin 2 | .keys .. => 0 | .note _ => 1

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
