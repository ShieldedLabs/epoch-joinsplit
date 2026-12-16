import Proofs.Hash.Poseidon.Frames
import Proofs.Arithmetic.Residues.FieldExport

/-! The tuned partial-round frame fuses two squarings and three matrix
equations. Its unit matrix row computes the fifth power product. The other
two rows reuse that result and eliminate it with checked coefficients. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix ResidueIdentity
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

private def span (p : Nat) : Span := ⟨p,255⟩
private def lane (i : Fin 3) := 2044+768*i.val
def fusedOutput (i : Fin 3) := 4855+255*i.val

def fusedSquare (second : Bool) : Leaf :=
  let x := if second then 4090 else lane 0
  ⟨.square (span x),[],span (if second then 4345 else 3835),span (if second then 4600 else 4090)⟩

structure Fused where
  m : M
  unit : Fin 3
  quotient : Fin 3 → Nat
  squarePlan : Bool → ResidueIdentity.Schedule
  rowPlan : Fin 3 → ResidueIdentity.Schedule

def Fused.row (a : Fused) (i : Fin 3) : Leaf :=
  let q : Span := ⟨a.quotient i,257⟩
  let r := span (fusedOutput i)
  let u := a.unit
  if i=u then
    ⟨.mul (span (lane 0)) (span 4600),[((a.m u 1).val,span (lane 1)),((a.m u 2).val,span (lane 2))],q,r⟩
  else
    ⟨.none,[((a.m i 0).val,span (fusedOutput u)),
      ((a.m i 1-a.m i 0*a.m u 1).val,span (lane 1)),((a.m i 2-a.m i 0*a.m u 2).val,span (lane 2))],q,r⟩

def Fused.check (a : Fused) (body : ChipBody) :=
  a.m a.unit 0 == 1 &&
  (List.finRange 3).all (fun i => FieldAdd.check body (768*i.val) (1+255*i.val) (766+255*i.val)
    (1531+768*i.val) (1787+768*i.val) (lane i) RecoveryJoinSplit.baseModulus) &&
  [false,true].all (fun b => (a.squarePlan b).check body (fusedSquare b)) &&
  (List.finRange 3).all (fun i => (a.rowPlan i).check body (a.row i))

private theorem field_output {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true)
    {s : ResidueIdentity.Schedule} {r : Leaf} (check : s.check body r) :
    r.remainder.read w = ((r.lhs w : Nat) : F).val := by
  rw [ZMod.val_natCast]
  exact (field_sound check one sat).2

private theorem cast_field {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true)
    {s : ResidueIdentity.Schedule} {r : Leaf} (check : s.check body r) :
    (r.remainder.read w : F) = (r.lhs w : F) := by
  rw [field_output sat one check,ZMod.natCast_zmod_val]

theorem fusedFrame_sound {a : Fused} {body : ChipBody} (ok : a.check body) {w : Nat → Bool}
    (sat : body.LocalHolds w) (one : w 0=true) (v c : V)
    (state : ∀ i : Fin 3, natAt w (1+255*i.val) = (v i).val)
    (constant : ∀ i : Fin 3, natAt w (766+255*i.val) = (c i).val) (i : Fin 3) :
    natAt w (fusedOutput i) = ((a.m *ᵥ sbox false (v+c)) i).val := by
  let h := v+c
  obtain ⟨⟨⟨unit,adds⟩,squares⟩,rows⟩ := (Bool.and_eq_true_iff.mp ok).imp_left
    (fun h => (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp)
  have single := beq_iff_eq.mp unit
  have add (j : Fin 3) : (natAt w (lane j) : F) = h j := by
    have s := state j
    have d := constant j
    have plus := FieldAdd.sound sat one (by decide)
      (List.all_eq_true.mp adds j (List.mem_finRange _))
      (show natAt w _ < RecoveryJoinSplit.baseModulus from s ▸ (v j).isLt)
      (show natAt w _ < RecoveryJoinSplit.baseModulus from d ▸ (c j).isLt)
    change natAt w (lane j) = (natAt w _+natAt w _) % RecoveryJoinSplit.baseModulus at plus
    rw [s,d] at plus
    change (natAt w (lane j) : F) = v j + c j
    rw [←ZMod.natCast_zmod_val (v j+c j),ZMod.val_add,←plus]
  have sq2 := cast_field sat one (List.all_eq_true.mp squares false (by simp))
  have sq4 := cast_field sat one (List.all_eq_true.mp squares true (by simp))
  change (natAt w 4090 : F) = ((natAt w (lane 0)*natAt w (lane 0)+0 : Nat) : F) at sq2
  change (natAt w 4600 : F) = ((natAt w 4090*natAt w 4090+0 : Nat) : F) at sq4
  simp only [Nat.add_zero,Nat.cast_mul,add,sq2] at sq2 sq4
  have power : (natAt w (lane 0) : F)*(natAt w 4600 : F) = (h 0)^5 := by rw [add,sq4];ring
  have row (j : Fin 3) := cast_field sat one (List.all_eq_true.mp rows j (List.mem_finRange _))
  have u := row a.unit
  simp only [Fused.row,ite_true,Leaf.lhs,Product.value,linearValue,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at u
  change (natAt w (fusedOutput a.unit) : F) = (natAt w (lane 0) : F)*(natAt w 4600 : F) +
    (a.m a.unit 1*(natAt w (lane 1) : F)+a.m a.unit 2*(natAt w (lane 2) : F)) at u
  rw [power,add,add] at u
  have actual : (natAt w (fusedOutput i) : F) = a.m i 0*(h 0)^5+a.m i 1*(h 1)+a.m i 2*(h 2) := by
    by_cases same : i=a.unit
    · subst i; rw [u,single,one_mul];ring
    · have other := row i
      simp only [Fused.row,ite_eq_right same,Leaf.lhs,Product.value,linearValue,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at other
      change (natAt w (fusedOutput i) : F) = a.m i 0*(natAt w (fusedOutput a.unit) : F) +
        ((a.m i 1-a.m i 0*a.m a.unit 1)*(natAt w (lane 1) : F)+
        (a.m i 2-a.m i 0*a.m a.unit 2)*(natAt w (lane 2) : F)) at other
      rw [other,u,add,add];ring
  have ret := field_output sat one (List.all_eq_true.mp rows i (List.mem_finRange _))
  have small : natAt w (fusedOutput i) < RecoveryJoinSplit.baseModulus := by
    have less : (((a.row i).lhs w : Nat) : F).val < RecoveryJoinSplit.baseModulus := ZMod.val_lt _
    rw [←ret] at less
    have dst : (a.row i).remainder = span (fusedOutput i) := by
      by_cases same : i=a.unit <;> simp only [Fused.row,same,↓reduceIte]
    rw [dst] at less
    exact less
  rw [show natAt w (fusedOutput i) = ((natAt w (fusedOutput i) : Nat) : F).val by rw [ZMod.val_natCast,Nat.mod_eq_of_lt small],actual]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,sbox,h,add_assoc]

def Fused.fromFields (m : M) (fields : Array (Leaf × ResidueIdentity.Schedule)) : Option Fused := do
  let some u := fields.find? (fun (row,_) => match row.product with | .mul .. => true | _ => false) | none
  let i := (u.1.remainder.pin-4855)/255
  guard (i<3 && u.1.remainder.pin == 4855+255*i)
  let mut squares := #[]
  for pin in [4090,4600] do
    let f ← fields.find? (fun (leaf,_) => leaf.remainder.pin == pin)
    squares := squares.push f.2
  let mut rows := #[]
  for j in List.finRange 3 do
    let f ← fields.find? (fun (leaf,_) => leaf.remainder.pin == fusedOutput j)
    rows := rows.push f
  guard (squares.size == 2 && rows.size == 3)
  let fallback := u.2
  return ⟨m,Fin.ofNat 3 i,fun j => (rows[j.val]?.getD u).1.quotient.pin,
    fun b => squares[b.toNat]?.getD fallback,fun j => (rows[j.val]?.getD u).2⟩

def fusedReturns (chip : ChipDef) := chip.output == Array.ofFn fun i : Fin 765 =>
  #[fusedOutput (Fin.ofNat 3 (i.val/255))+i.val%255]

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
