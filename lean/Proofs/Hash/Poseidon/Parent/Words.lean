import Proofs.Hash.Poseidon.Round.Batch
import Proofs.Compiler.Wiring.RelayWriter
import Proofs.Curve.Addition.Ports

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof.PermutationParent
open CompiledWitness Matrix Reduction PackedAdder PointFrame
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

def afterRound (s : Schedule) (x y : F) (i : Fin 64) : V :=
  optimizedPrefix s (initial x y) (i.val+1) i.isLt

def region (atPin : Fin 64 → Nat) (j : Fin 65) : BusWriter.Region :=
  if zero : j.val=0 then ⟨1,510⟩ else ⟨atPin ⟨j.val-1,by omega⟩,765⟩

noncomputable def values (s : Schedule) (x y : F) (j : Fin 65) (k : Nat) :=
  if zero : j.val=0 then (if k<255 then x else y).val.testBit (k%255)
  else ((afterRound s x y ⟨j.val-1,by omega⟩) (Fin.ofNat 3 (k/255))).val.testBit (k%255)

structure Words (atPin : Fin 64 → Nat) (s : Schedule) (x y : F) (w : Nat → Bool) : Prop where
  first : Reads w 1 x
  second : Reads w 256 y
  states : ∀ (i : Fin 64) (j : Fin 3), Reads w (atPin i+255*j.val) (afterRound s x y i j)

/-- The two input field elements and all 64 three-word round returns are
stored in their actual parent segments. -/
theorem buffered {atPin cap} (space : BusWriter.valid (region atPin) cap) (s : Schedule) (x y : F) (old : Nat → Bool)
    (one : old 0=true) :
    let w := BusWriter.write (region atPin) (values s x y) old
    w 0=true ∧ Words atPin s x y w := by
  let w := BusWriter.write (region atPin) (values s x y) old
  have first (k) (hk : k<255) := BusWriter.atBit space (values s x y) old (0 : Fin 65) k (by change k<510;omega)
  have second (k) (hk : k<255) := BusWriter.atBit space (values s x y) old (0 : Fin 65) (255+k) (by change 255+k<510;omega)
  refine ⟨(BusWriter.unit space ..).trans one,⟨PositionalPorts.readsOfBits (fun k hk => ?_),
    PositionalPorts.readsOfBits (fun k hk => ?_),fun i j => PositionalPorts.readsOfBits (fun k hk => ?_)⟩⟩
  · simpa only [region,Fin.val_zero,dite_true,values,ite_eq_left hk,Nat.mod_eq_of_lt hk] using first k hk
  · simpa only [region,Fin.val_zero,dite_true,values,ite_eq_right (show ¬255+k<255 by omega),
      show (255+k)%255=k by omega,show 1+(255+k)=256+k by omega] using second k hk
  · let slot : Fin 65 := ⟨i.val+1,by omega⟩
    have idI : (⟨slot.val-1,by dsimp [slot];omega⟩ : Fin 64)=i := Fin.ext (by simp [slot])
    have notZero : slot.val≠0 := by dsimp [slot];omega
    have read := BusWriter.atBit space (values s x y) old slot (255*j.val+k) (by
      simp only [region,dite_eq_right notZero];omega)
    simpa only [region,dite_eq_right notZero,idI,values,show (255*j.val+k)%255=k by omega,
      show (255*j.val+k)/255=j.val by omega,Fin.ofNat_val_eq_self,Nat.add_assoc] using read

theorem Words.ofFields {atPin s x y w z}
    (read : ∀ (j : Fin 65) (k), k<(region atPin j).width →
      z ((region atPin j).start+k)=w ((region atPin j).start+k))
    (h : Words atPin s x y w) : Words atPin s x y z := by
  constructor
  · apply PositionalPorts.readsOfBits
    intro k hk
    exact (read 0 k (by change k<510;omega)).trans (readBit h.first hk)
  · apply PositionalPorts.readsOfBits
    intro k hk
    have a := read 0 (255+k) (by change 255+k<510;omega)
    change z (1+(255+k))=w (1+(255+k)) at a
    exact (by simpa only [show 1+(255+k)=256+k by omega] using a : z (256+k)=w (256+k)).trans (readBit h.second hk)
  · intro i j
    apply PositionalPorts.readsOfBits
    intro k hk
    let slot : Fin 65 := ⟨i.val+1,by omega⟩
    have hSlot : slot.val≠0 := by dsimp [slot];omega
    have idI : (⟨slot.val-1,by dsimp [slot];omega⟩ : Fin 64)=i := Fin.ext (by simp [slot])
    have a := read slot (255*j.val+k) (by simp only [region,dite_eq_right hSlot];omega)
    simpa only [region,dite_eq_right hSlot,idI,←Nat.add_assoc] using a.trans (by
      simpa only [region,dite_eq_right hSlot,idI,Nat.add_assoc] using readBit (h.states i j) hk)

theorem Words.transport {atPin cap s x y w z} (space : BusWriter.valid (region atPin) cap)
    (keep : ∀ p≤cap,z p=w p) (h : Words atPin s x y w) : Words atPin s x y z :=
  h.ofFields fun j _ hk => keep _ (BusWriter.address space j hk)

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof.PermutationParent
