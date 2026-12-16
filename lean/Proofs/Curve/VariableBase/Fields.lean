import Proofs.Curve.VariableBase.Placement
import Proofs.Curve.FixedBase.FieldPlacement

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV.Products
open PointFrame PositionalPorts PoseidonProof RecoveryJoinSplit RecoveryBlake2 CompiledWitness FixedLookup
open RecoveryJoinSplit.PallasGroup.ScalarSplit (image)
local instance : NeZero baseModulus := ⟨by decide⟩
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The first operand is either a caller pin or the literal endomorphism coefficient. -/
structure Call where
  first : Option Nat
  second : Nat
  result : Nat
  sq : Bool

def square (x y : Nat) : Call := ⟨some x,x,y,true⟩
def schedule (j : Fin 17) : Call := match j.val with
  | 0 => square 766 1788
  | 1 => ⟨some 1788,766,2043,false⟩
  | 2 => square 1021 3066
  | 3 => square 1 3321
  | 4 => ⟨none,1,4087,false⟩
  | 5 => ⟨none,766,4342,false⟩
  | 6 => square 4597 7659
  | 7 => square 5618 7914
  | 8 => square 4087 110228
  | _ => let x := offset (j.val-9)
         square x (x+510)

def Call.Ready (r : Call) (w : Nat → Bool) := ∃ x y : F,
  (match r.first with | some a => Reads w a x | none => x=(zeta:F)) ∧
  Reads w r.second y ∧ Reads w r.result (x*(if r.sq then x else y))

theorem ready {b d w v p z split digit} (r : Complete b d w v p z split digit)
    (j : Fin 17) : (schedule j).Ready z := by
  let q := (natAt w 511:Int) • p
  have h : Header p q z := r.entries.1
  by_cases lo : j.val<9
  · have z1 : Reads z 4087 ((zeta:F)*X p) := by rw [←endoX]; exact h.fp
    have z2 : Reads z 4342 ((zeta:F)*X q) := by rw [←negX q,←endoX];exact h.fn
    match j with
    | ⟨0,_⟩ => exact ⟨X q,X q,h.hint.reads.1,h.hint.reads.1,h.square⟩
    | ⟨1,_⟩ => exact ⟨XX q,X q,h.square,h.hint.reads.1,h.cube⟩
    | ⟨2,_⟩ => exact ⟨Y q,Y q,h.hint.reads.2,h.hint.reads.2,h.ys⟩
    | ⟨3,_⟩ => exact ⟨X p,X p,h.base.reads.1,h.base.reads.1,h.pp⟩
    | ⟨4,_⟩ => exact ⟨_,X p,rfl,h.base.reads.1,z1⟩
    | ⟨5,_⟩ => exact ⟨_,X q,rfl,h.hint.reads.1,z2⟩
    | ⟨6,_⟩ => exact ⟨X (plus p),_,h.ap.1,h.ap.1,h.apSq⟩
    | ⟨7,_⟩ => exact ⟨X (minus p),_,h.am.1,h.am.1,h.amSq⟩
    | ⟨8,_⟩ => exact ⟨X (image p),_,h.fp,h.fp,r.imageSq⟩
    | ⟨_+9,_⟩ => simp at lo
  let i : Fin 8 := ⟨j.val-9,by omega⟩
  have addr : schedule j=square (offset i.val) (offset i.val+510) := by
    fin_cases j <;> first | rfl | contradiction
  rw [addr]
  have e := r.entries.2 i i.isLt
  exact ⟨X (FourWindows.entry p (-q) i),_,e.point.1,e.point.1,e.sq⟩

/-- A local three-word view for the arithmetic witness builder.
Only the references checked below are used in the compiled instance. -/
noncomputable def bus (x y z : F) (k : Nat) :=
  if k<255 then x.val.testBit k else if k<510 then y.val.testBit (k-255) else z.val.testBit (k-510)

theorem busReads (x y z : F) : Reads (bus x y z) 0 x ∧ Reads (bus x y z) 255 y ∧ Reads (bus x y z) 510 z := by
  refine ⟨readsOfBits ?_,readsOfBits ?_,readsOfBits ?_⟩ <;> intro i hi <;>
    simp [bus,hi,show 255+i<510 by omega,show ¬255+i<255 by omega,show ¬510+i<255 by omega,
      show ¬510+i<510 by omega]

def Call.source (r : Call) (g : ChipGroup) (i k : Nat) : Refs :=
  match r.first with
  | none => constant ((zeta:F).val.testBit k)
  | some p => wire g i (p+k)

structure Site {C} (g : GroupMember C) (i : Nat) (r : Call) (f : PortProduct C r.sq) (ix : PortIndex) where
  inv : Nat
  live : inv<f.member.group.invocations
  pins : f.member.group.body.checkPinBounds
  space : max (if r.sq then 255 else 510) (f.resultPin+254) ≤ 64*f.member.group.body.usedWords
  inside : max (r.first.getD 0) (max r.second r.result)+254 ≤ 64*g.group.body.usedWords
  left : ∀ k : Fin 255, bound C ix (f.member.group.pinRef inv (1+k.val)) (r.source g.group i k.val)
  right : r.sq=false → ∀ k : Fin 255, bound C ix (f.member.group.pinRef inv (256+k.val)) (wire g.group i (r.second+k.val))
  result : ∀ k : Fin 255, bound C ix (g.group.pinRef i (r.result+k.val)) (wire f.member.group inv (f.resultPin+k.val))

def locate? {C} (g : GroupMember C) (i : Nat) (r : Call) (f : PortProduct C r.sq) (ix : PortIndex)
    (inv : Nat) (layout : Tuned.Placement C) : Option (Site g i r f ix) := do
  if h : inv<f.member.group.invocations ∧
      max (if r.sq then 255 else 510) (f.resultPin+254) ≤ 64*f.member.group.body.usedWords ∧
      max (r.first.getD 0) (max r.second r.result)+254 ≤ 64*g.group.body.usedWords ∧
      (∀ k : Fin 255, bound C ix (f.member.group.pinRef inv (1+k.val)) (r.source g.group i k.val)=true) ∧
      (r.sq=false → ∀ k : Fin 255, bound C ix (f.member.group.pinRef inv (256+k.val)) (wire g.group i (r.second+k.val))=true) ∧
      (∀ k : Fin 255, bound C ix (g.group.pinRef i (r.result+k.val)) (wire f.member.group inv (f.resultPin+k.val))=true) then
    let ⟨a,b,c,d,e,p⟩ := h
    return ⟨inv,a,layout.pins _ f.member.member,b,c,d,e,p⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV.Products
