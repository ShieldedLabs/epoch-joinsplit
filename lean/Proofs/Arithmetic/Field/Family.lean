import Proofs.Hash.Poseidon.Fused

/-! The field contracts at the actual input and output pins of the shared
Pallas multiplication, squaring and three-coordinate matrix frame bodies. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix ResidueIdentity
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

inductive Arithmetic where
  | square
  | mul
  | matrix (m : M)
  deriving DecidableEq

def Arithmetic.inputs : Arithmetic → Nat | .square => 1 | .mul => 2 | .matrix _ => 3
def Arithmetic.outputs : Arithmetic → Nat | .square | .mul => 1 | .matrix _ => 3
def operandPin (i : Nat) := 1+255*i

def Arithmetic.value (a : Arithmetic) (v : Nat → F) (j : Nat) : F := match a with
  | .square => v 0*v 0
  | .mul => v 0*v 1
  | .matrix m => (m *ᵥ ![v 0,v 1,v 2]) (Fin.ofNat 3 j)

def Arithmetic.row (a : Arithmetic) (j : Nat) : Leaf := match a with
  | .square => ⟨.square ⟨1,255⟩,[],⟨256,255⟩,⟨511,255⟩⟩
  | .mul => ⟨.mul ⟨1,255⟩ ⟨256,255⟩,[],⟨511,255⟩,⟨766,255⟩⟩
  | .matrix m =>
    let i := Fin.ofNat 3 j
    ⟨.none,[((m i 0).val,⟨1,255⟩),((m i 1).val,⟨256,255⟩),((m i 2).val,⟨511,255⟩)],
      ⟨1531+257*j,257⟩,⟨766+255*j,255⟩⟩

def Arithmetic.output (a : Arithmetic) (j : Nat) := (a.row j).remainder.pin

def Arithmetic.certified (a : Arithmetic) (body : ChipBody) (s : Nat → ResidueIdentity.Schedule) :=
  (List.range a.outputs).all (fun j => (s j).check body (a.row j))

def Arithmetic.Spec (a : Arithmetic) (body : ChipBody) := ∀ w : Nat → Bool, body.LocalHolds w → w 0=true →
  ∀ j < a.outputs, natAt w (a.output j) = (a.value (fun i => (natAt w (operandPin i) : F)) j).val

theorem arithmeticFamily_sound {a : Arithmetic} {body : ChipBody} {s : Nat → ResidueIdentity.Schedule}
    (ok : a.certified body s) : a.Spec body := by
  intro w sat one j hj
  have field := (field_sound (List.all_eq_true.mp ok j (List.mem_range.mpr hj)) one sat).2
  have rhs : ((a.row j).lhs w : F) = a.value (fun i => (natAt w (operandPin i) : F)) j := by
    cases a with
    | square | mul => simp [Arithmetic.row,Leaf.lhs,Product.value,linearValue,Arithmetic.value,operandPin,
        Span.read,natAt,ResidueSplit.word,Canonical.value,Nat.cast_mul]
    | matrix m =>
      simp only [Arithmetic.row,Leaf.lhs,Product.value,linearValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero,Nat.zero_add,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
      change m _ 0*(natAt w 1 : F)+(m _ 1*(natAt w 256 : F)+m _ 2*(natAt w 511 : F)) = _
      simp [Arithmetic.value,Matrix.mulVec,dotProduct,Fin.sum_univ_three,operandPin,add_assoc]
  rw [←rhs,ZMod.val_natCast]
  cases a <;> exact field

def Arithmetic.usesReturns (a : Arithmetic) (d : ChipDef) :=
  d.output == Array.ofFn fun i : Fin (255*a.outputs) => #[a.output (i.val/255)+i.val%255]

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
