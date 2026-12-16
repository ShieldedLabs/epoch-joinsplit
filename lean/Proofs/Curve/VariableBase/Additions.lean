import Proofs.Curve.VariableBase.Placement
import Proofs.Curve.Addition.Batch

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PointFrame PoseidonProof RecoveryBlake2 RecoveryJoinSplit CompiledWitness
open RecoveryJoinSplit.PallasGroup (G forget lift forget_add forget_onCurve)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (image combine)
open FourWindows (sign)
local instance : Fact baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192
attribute [local irreducible] Orchard.parameters keys Point.scale

def owner (u : Fin 26) : Fin 2 := ⟨u.val/13,by omega⟩
def item (u : Fin 26) := u.val%13
def addressPin (j : Nat) := match j with
  | 0 => 4597 | 1 => 5618 | 2 => 6128 | 3 => 7149 | 12 => 114308
  | _ => 9191+2301*(j-4)

noncomputable def argsFor (p n : G) (w : Nat → Bool) (j : Nat) : G × G :=
  if j=0 then (p,image p) else if j=1 then (p,-image p) else
  if j=2 then (n,image n) else if j=3 then (n,-image n) else
  if j=12 then (combine ((w 27664).toNat:Int) ((w 27730).toNat:Int) p,
    combine ((w 27796).toNat:Int) ((w 27862).toNat:Int) n)
  else let k := j-4
       (combine 1 (sign (k.testBit 2)) p,combine (sign (k.testBit 1)) (sign (k.testBit 0)) n)

noncomputable def argumentsFor {s t} (valid : transferRules Orchard.parameters s t)
    (w : Fin 2 → Nat → Bool) (u : Fin 26) :=
  let i := owner u
  let p := lift (t.inputs i).gd (valid.2.2 i).1.1
  argsFor p (-((natAt (seed t i) 511:Int) • p)) (w i) (item u)

structure Sums {C} (a : Batch C) where
  net : AdditionNetwork C
  select : Fin 26 → Fin net.groups.parent.member.group.invocations
  distinct : Function.Injective select
  capacity : 27598≤64*a.caller.group.body.usedWords
  wired : ∀ (u : Fin 26) (k : Fin 510), bound C a.ops.ix
    (a.caller.group.pinRef (owner u).val (addressPin (item u)+k.val))
    (wire net.groups.parent.member.group (net.inv (select u,0)) (net.groups.parent.t.outPin+k.val))=true

def sums? {C} (a : Batch C) (net : AdditionNetwork C) : Option (Sums a) := do
  let n := net.groups.parent.member.group.invocations
  let picks ← Vector.ofFnM (n:=26) fun u => do
    let c ← a.ops.atPin (owner u).val (addressPin (item u))
    if h : c.childIndex<n then return (⟨c.childIndex,h⟩ : Fin n) else none
  if h : Function.Injective picks.get ∧ 27598≤64*a.caller.group.body.usedWords ∧
    ∀ (u : Fin 26) (k : Fin 510), bound C a.ops.ix
      (a.caller.group.pinRef (owner u).val (addressPin (item u)+k.val))
      (wire net.groups.parent.member.group (net.inv (picks.get u,0)) (net.groups.parent.t.outPin+k.val))=true then
    return ⟨net,picks.get,h.1,h.2.1,h.2.2⟩
  else none

def order := (List.finRange 26).product (List.finRange 4)

def Sums.inv {C a} (b : @Sums C a) (x : SiteIndex 26) := b.net.inv (b.select x.1,x.2)
def Sums.loc {C a} (b : @Sums C a) (x : SiteIndex 26) : Invocation :=
  ⟨(b.net.groups.atRole x.2).group,b.inv x⟩
def Sums.writes {C a} (b : @Sums C a) := order.map b.loc
def Sums.locations {C a} (b : @Sums C a) := a.locations ++ b.writes

def Sums.Placed {C a} (b : @Sums C a) {s t} (valid : transferRules Orchard.parameters s t) (W : Witness C.numWords) :=
  ∃ raw : Fin 2 → Role → Nat → Bool,
    (∀ i, Finished a (seed t i) (splitSeed t i)
      (lift (t.inputs i).gd (valid.2.2 i).1.1) (raw i .caller) (raw i .split) (fun j => raw i (.digit j))) ∧
    (∀ v : Job, let x := a.atJob v
      ∀ k≤64*x.group.body.usedWords, x.group.pinVal W x.index k=raw v.1 v.2 k) ∧
    let ops := argumentsFor valid (fun i => raw i .caller)
    PlacedAdditions b.net.groups b.inv b.net.index (fun j => forget (ops j).1) (fun j => forget (ops j).2) W

theorem Sums.Placed.digits {C a} {b : @Sums C a} {s t} {valid : transferRules Orchard.parameters s t} {W}
    (h : b.Placed valid W) : a.Placed valid W := by
  obtain ⟨raw,r,p,_⟩ := h
  exact ⟨raw,r,p⟩

theorem Sums.install {C a} (b : @Sums C a) {s t} (valid : transferRules Orchard.parameters s t)
    {pub : Witness C.publicWords} (old : Witness C.numWords) (publicOld : C.toInstance.PublicHolds pub old)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (apart : Invocation.separate b.writes a.locations) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ b.Placed valid W ∧ Invocation.Untouched b.locations old W := by
  obtain ⟨mid,mp,⟨raw,r,p⟩,km⟩ := a.install valid old publicOld words
  let ops := argumentsFor valid (fun i => raw i .caller)
  have place := b.net.placed.select b.select b.distinct
  obtain ⟨W,wp,adds,keep⟩ := place.install mid mp words (fun j => forget (ops j).1) (fun j => forget (ops j).2)
    (fun j => forget_onCurve _) (fun j => forget_onCurve _)
  have ku : Invocation.Untouched b.writes mid W := fun v hv miss => keep _ hv.1 _ hv.2
    (fun j => miss _ (List.mem_map.mpr ⟨j,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩))
  refine ⟨W,wp,⟨raw,r,?_,adds⟩,fun v hv miss =>
    (km v hv (fun x hx => miss x (List.mem_append_left _ hx))).trans
      (ku v hv (fun x hx => miss x (List.mem_append_right _ hx)))⟩
  intro v _ k hk
  exact (ku (a.atJob v) ⟨(a.member v.2).member,a.live v⟩
    (Invocation.outsideOfSeparate apart (List.mem_map.mpr ⟨v,every _,rfl⟩)) k hk).trans (p v k hk)

theorem Sums.Placed.move {C a} {b : @Sums C a} {s t} {valid : transferRules Orchard.parameters s t} {W U}
    (h : b.Placed valid W) (stable : ∀ v∈b.locations, v.Active C → v.Kept W U) : b.Placed valid U := by
  obtain ⟨raw,r,p,adds⟩ := h
  have place := b.net.placed.select b.select b.distinct
  refine ⟨raw,r,fun v k hk => ?_,adds.transport place (fun j =>
    stable (b.loc j) (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩))
      ⟨(b.net.groups.atRole j.2).member,place.active j⟩)⟩
  exact (stable (a.atJob v) (List.mem_append_left _ (List.mem_map.mpr ⟨v,every _,rfl⟩))
    ⟨(a.member v.2).member,a.live v⟩ k hk).trans (p v k hk)

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
