import Proofs.Curve.Addition.ValidatedAddWitness
import Proofs.Arithmetic.Binary.Words
import Proofs.Hash.Poseidon.ExportTrace
import Proofs.Curve.Addition.Calls

namespace Ironwood.R1CS.Circuit.JoinSplit.BinaryWords
open PoseidonProof

def Toom.SquareCalls (d : ChipDef) (w : Nat → Bool) := ∀ (i : Nat) (site : CallSite), d.calls[i]?=some site →
  ∀ x : Bus, site.args=ArgBus.ofBus x → site.retBits=2*x.size →
    value w (pins site.retPin site.retBits)=value w x^2

def registered {C : ChipCircuit} {kind : Arithmetic} (f : PointFrame.CertifiedArithmetic C kind) : Registered C :=
  ⟨kind,f.group,f.member,f.output,f.contract⟩

end Ironwood.R1CS.Circuit.JoinSplit.BinaryWords


namespace Ironwood.R1CS.Circuit.JoinSplit.PointFrame
open PackedAdder Reduction PoseidonProof
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

structure ProductGroup (C : ChipCircuit) (sq : Bool) where
  member : GroupMember C
  chip : ChipDef
  body : member.group.body=chip.body
  write : ResidueIdentity.ProductFrame chip sq

/-- Constructive operand and return interface for residue products. -/
structure PortProduct (C : ChipCircuit) (sq : Bool) where
  member : GroupMember C
  chip : ChipDef
  body : member.group.body=chip.body
  resultPin : Nat
  resultBit : ∀ z (k : Fin 255), parity z (chip.output[k.val]?.getD #[]).toList=z (resultPin+k.val)
  make : ∀ {w first second ret} {x y : F}, Reads w first x → Reads w second y →
    Reads w ret (x*(if sq then x else y)) →
    ∃ child, ChordFrame.ProductConnection chip sq w first second ret child ∧ BinaryWords.Toom.SquareCalls chip child

def ProductGroup.ports? {C sq} (g : ProductGroup C sq) : Option (PortProduct C sq) := do
  if empty : g.chip.calls.size=0 then
    return ⟨g.member,g.chip,g.body,ResidueIdentity.productQ sq+255,by
      intro z k; simp [g.write.output,k.isLt,parity],by
      intro w first second ret x y hx hy hr
      obtain ⟨c,connected⟩ := ChordFrame.connectProduct g.write hx hy hr
      refine ⟨c,connected,?_⟩
      intro i s h
      rw [Array.getElem?_eq_none (by rw [empty]; omega)] at h
      contradiction⟩
  else none


end Ironwood.R1CS.Circuit.JoinSplit.PointFrame
