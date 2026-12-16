import Proofs.Arithmetic.Field.ProductConnection
import Proofs.Compiler.Witness.Index
import Proofs.Compiler.Witness.Batch
import Proofs.Transaction.Notes.PrfCopies

namespace Ironwood.R1CS.Circuit.JoinSplit.PointFrame
open PackedAdder PoseidonProof RecoveryBlake2 CompiledWitness
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PointAddition (coordinates)
open ResidueIdentity (ProductFrame productQ)
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

/-- The parent and the three field-operation invocations, in call order. -/
structure AdditionGroups (C : ChipCircuit) where
  parent : HonestAddition C
  mul : PortProduct C false
  sq : PortProduct C true

def AdditionGroups.atRole {C} (g : AdditionGroups C) : Fin 4 → GroupMember C :=
  ![g.parent.member,g.mul.member,g.sq.member,g.mul.member]

/-- Each of the eight physical 255-bit copy buses as destination and source
(role, first pin). Roles 1 and 3 are distinct invocations of the multiplier. -/
private def ports {C} (g : AdditionGroups C) : Fin 8 → (Fin 4 × Nat) × (Fin 4 × Nat) :=
  ![((1,1),(0,6896)),((1,256),(0,6641)),((0,7407),(1,g.mul.resultPin)),
    ((2,1),(0,6896)),((0,7662),(2,g.sq.resultPin)),
    ((3,1),(0,6896)),((3,256),(0,9195)),((0,9450),(3,g.mul.resultPin))]

private def portsAgree {C} (g : AdditionGroups C) (v : Fin 4 → Nat → Bool) := ∀ (b : Fin 8) (k : Fin 255),
  v (ports g b).1.1 ((ports g b).1.2+k.val)=v (ports g b).2.1 ((ports g b).2.2+k.val)

private theorem parentResult {C} (f : HonestAddition C) (v : Nat → Bool) (k : Fin 510) :
    parity v (f.chip.output[k.val]?.getD #[]).toList=v (f.t.outPin+k.val) := by
  have checked := f.result
  simp only [PointSelectors.Tail.check,Bool.and_eq_true,beq_iff_eq] at checked
  simp [checked.1.2,k.isLt,parity]

/-- These are the caller-visible inputs and outputs on the physical parent. -/
structure AdditionPortValues {C} (g : AdditionGroups C) (p q : Point) (v : Nat → Bool) : Prop where
  left : ∀ k : Fin 510, v (1+k.val)=coordBit (coordinates p) k
  right : ∀ k : Fin 510, v (511+k.val)=coordBit (coordinates q) k
  squareX : ∀ k : Fin 255, v (1021+k.val)=((coordinates p).1*(coordinates p).1).val.testBit k.val
  result : ∀ k : Fin 510, v (g.parent.t.outPin+k.val)=coordBit (coordinates (p.add q)) k

private theorem localProgram {C} (g : AdditionGroups C) {p q : Point} (hp : p.onCurve) (hq : q.onCurve) :
    ∃ v : Fin 4 → Nat → Bool, (∀ r, v r 0=true) ∧
      (∀ r, (g.atRole r).group.body.LocalHolds (v r)) ∧
      AdditionPortValues g p q (v 0) ∧ portsAgree g v ∧ BinaryWords.Toom.SquareCalls g.sq.chip (v 2) := by
  obtain ⟨a,one,sat,buses,ret⟩ := g.parent.parent hp hq
  obtain ⟨b,x,_⟩ := g.mul.make buses.slope buses.den buses.mul
  obtain ⟨c,y,calls⟩ := g.sq.make buses.slope buses.slope buses.square
  obtain ⟨d,z,_⟩ := g.mul.make buses.slope buses.delta buses.deltaProduct
  let v : Fin 4 → Nat → Bool := ![a,b,c,d]
  refine ⟨v,?_,?_,?_,?_,calls⟩
  · intro r
    fin_cases r
    exacts [one,x.unit,y.unit,z.unit]
  · intro r
    fin_cases r
    exacts [sat,g.mul.body ▸ x.holds,g.sq.body ▸ y.holds,g.mul.body ▸ z.holds]
  · exact ⟨pairBits buses.args.x buses.args.y,pairBits buses.args.u buses.args.v,
      fun k => readBit buses.args.squareX k.isLt,fun k => (parentResult g.parent a k).symm.trans (ret k)⟩
  · intro i k
    fin_cases i
    exacts [x.left k,x.right rfl k,(x.output k).symm.trans (g.mul.resultBit b k),
      y.left k,(y.output k).symm.trans (g.sq.resultBit c k),
      z.left k,z.right rfl k,(z.output k).symm.trans (g.mul.resultBit d k)]

abbrev SiteIndex (n : Nat) := Fin n × Fin 4

private def siteList (n : Nat) : List (SiteIndex n) :=
  (List.finRange n).flatMap fun j => (List.finRange 4).map (fun r => (j,r))

private theorem siteMem {n} (s : SiteIndex n) : s∈siteList n :=
  List.mem_flatMap.mpr ⟨s.1,List.mem_finRange _,List.mem_map.mpr ⟨s.2,List.mem_finRange _,rfl⟩⟩

def frameKey {C n} (g : AdditionGroups C) (inv : SiteIndex n → Nat) (s : SiteIndex n) :=
  ((g.atRole s.2).group.wordBase,inv s)

private def physical {C n} (g : AdditionGroups C) (inv : SiteIndex n → Nat)
    (j : Fin n) (port : Fin 4 × Nat) (k : Fin 255) :=
  (g.atRole port.1).group.pinRef (inv (j,port.1)) (port.2+k.val)

def copyEquation {C n} (g : AdditionGroups C) (inv : SiteIndex n → Nat)
    (j : Fin n) (b : Fin 8) (k : Fin 255) :=
  equation (physical g inv j (ports g b).1 k) [physical g inv j (ports g b).2 k]

/-- Export-time checks bind all eight copy buses and their distinct frame
addresses. The assignment can later be instantiated with any on-curve points. -/
structure AdditionPlacement {C n} (g : AdditionGroups C) (inv : SiteIndex n → Nat) (ix : PortIndex) : Prop where
  active : ∀ s, inv s<(g.atRole s.2).group.invocations
  unique : Function.Injective (frameKey g inv)
  bounds : ∀ r, (g.atRole r).group.body.checkPinBounds
  callerSpace : max 1275 (g.parent.t.outPin+509) ≤ 64*g.parent.member.group.body.usedWords
  laneSpace : ∀ b : Fin 8, ∀ p ∈ [(ports g b).1,(ports g b).2], p.2+254≤64*(g.atRole p.1).group.body.usedWords
  copies : ∀ (j : Fin n) (b : Fin 8) (k : Fin 255),
    bound C ix (physical g inv j (ports g b).1 k) [physical g inv j (ports g b).2 k]

def checkPlacement {C n} (g : AdditionGroups C) (inv : SiteIndex n → Nat) (ix : PortIndex) :
    Option (PLift (AdditionPlacement g inv ix)) := do
  let distinct ← uniqueAddresses? (siteList n) siteMem (frameKey g inv)
  if h : (∀ s, inv s<(g.atRole s.2).group.invocations) ∧
      (∀ r, (g.atRole r).group.body.checkPinBounds=true) ∧
      max 1275 (g.parent.t.outPin+509) ≤ 64*g.parent.member.group.body.usedWords ∧
      (∀ b : Fin 8, ∀ p ∈ [(ports g b).1,(ports g b).2], p.2+254≤64*(g.atRole p.1).group.body.usedWords) ∧
      (∀ (j : Fin n) (b : Fin 8) (k : Fin 255),
        bound C ix (physical g inv j (ports g b).1 k) [physical g inv j (ports g b).2 k]=true) then
    return ⟨⟨h.1,distinct.down,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
  else none

/-- A caller can install only the additions it owns while leaving the other
invocations of these same arithmetic groups available to their callers. -/
theorem AdditionPlacement.select {C n m} {g : AdditionGroups C} {inv : SiteIndex n → Nat} {ix}
    (layout : AdditionPlacement g inv ix) (pick : Fin m → Fin n) (distinct : Function.Injective pick) :
    AdditionPlacement g (fun s : SiteIndex m => inv (pick s.1,s.2)) ix := by
  refine ⟨fun s => layout.active (pick s.1,s.2),?_,layout.bounds,layout.callerSpace,layout.laneSpace,
    fun j => layout.copies (pick j)⟩
  intro x y same
  have eqn : (pick x.1,x.2)=(pick y.1,y.2) := layout.unique same
  exact Prod.ext (distinct (congrArg Prod.fst eqn)) (congrArg (fun z : Fin n × Fin 4 => z.2) eqn)

def additionInvocations (n : Nat) (calls : Array ChildUse) : Option (SiteIndex n → Nat) := do
  let table ← Vector.ofFnM (n := n) fun j => do
    let find := fun ret => (calls.find? (fun a => a.parentIndex==j.val && a.site.retPin==ret)).map (·.childIndex)
    let den ← find 7407
    let sq ← find 7662
    let diff ← find 9450
    return #v[j.val,den,sq,diff]
  return fun s => table[s.1][s.2]

structure AdditionNetwork (C : ChipCircuit) where
  groups : AdditionGroups C
  inv : SiteIndex groups.parent.member.group.invocations → Nat
  index : PortIndex
  placed : AdditionPlacement groups inv index

structure PlacedAdditions {C n} (g : AdditionGroups C) (inv : SiteIndex n → Nat) (ix : PortIndex)
    (p q : Fin n → Point) (W : Witness C.numWords) : Prop where
  gates : ∀ s, (g.atRole s.2).group.body.LocalHolds ((g.atRole s.2).group.pinVal W (inv s))
  ports : ∀ j, AdditionPortValues g (p j) (q j) (g.parent.member.group.pinVal W (inv (j,0)))
  busValues : ∀ j, portsAgree g (fun r => (g.atRole r).group.pinVal W (inv (j,r)))
  copies : ∀ j b k, Path.ZeroLane W (ix (copyEquation g inv j b k))
  squareCalls : ∀ j, ∃ v, BinaryWords.Toom.SquareCalls g.sq.chip v ∧
    ∀ k≤64*g.sq.member.group.body.usedWords, g.sq.member.group.pinVal W (inv (j,2)) k=v k

private theorem placeBuses {C n} {g : AdditionGroups C} {inv : SiteIndex n → Nat} {ix}
    (layout : AdditionPlacement g inv ix) (W : Witness C.numWords) (j : Fin n)
    {v : Fin 4 → Nat → Bool} (correct : portsAgree g v)
    (read : ∀ r p, p≤64*(g.atRole r).group.body.usedWords → (g.atRole r).group.pinVal W (inv (j,r)) p=v r p) :
    portsAgree g (fun r => (g.atRole r).group.pinVal W (inv (j,r))) := by
  intro b k
  have bit (port : Fin 4 × Nat) (mem : port∈[(ports g b).1,(ports g b).2]) :
      (g.atRole port.1).group.pinVal W (inv (j,port.1)) (port.2+k.val)=v port.1 (port.2+k.val) :=
    read _ _ (by have := layout.laneSpace b port mem;have := k.isLt;omega)
  exact (bit _ (by simp)).trans ((correct b k).trans (bit _ (by simp)).symm)

private theorem physicalBuses {C n} {g : AdditionGroups C} {inv : SiteIndex n → Nat} {ix}
    (layout : AdditionPlacement g inv ix) (W : Witness C.numWords) (j : Fin n)
    (correct : portsAgree g (fun r => (g.atRole r).group.pinVal W (inv (j,r)))) :
    ∀ b k, Path.ZeroLane W (ix (copyEquation g inv j b k)) := by
  intro b k
  apply NoteParent.copied (layout.copies j b k)
  simpa only [eval,Bool.xor_false,ChipGroup.pinVal,physical] using correct b k

theorem PlacedAdditions.transport {C n} {g : AdditionGroups C} {inv : SiteIndex n → Nat} {ix p q}
    {old W : Witness C.numWords} (prior : PlacedAdditions g inv ix p q old) (layout : AdditionPlacement g inv ix)
    (read : ∀ (s : SiteIndex n) k, k≤64*(g.atRole s.2).group.body.usedWords →
      (g.atRole s.2).group.pinVal W (inv s) k=(g.atRole s.2).group.pinVal old (inv s) k) :
    PlacedAdditions g inv ix p q W := by
  have lanes j := placeBuses layout W j (prior.busValues j) (fun r => read (j,r))
  refine ⟨?_,?_,lanes,fun j => physicalBuses layout W j (lanes j),?_⟩
  · intro s e
    have eqn := localEq (layout.bounds s.2) (read s)
    rw [eqn .a e,eqn .b e,eqn .c e]
    exact prior.gates s e
  · intro j
    have same := read (j,0)
    change ∀ k, k≤64*g.parent.member.group.body.usedWords → _ at same
    have facts := prior.ports j
    have range := layout.callerSpace
    constructor
    · intro k;exact (same _ (by have := k.isLt;omega)).trans (facts.left k)
    · intro k;exact (same _ (by have := k.isLt;omega)).trans (facts.right k)
    · intro k;exact (same _ (by have := k.isLt;omega)).trans (facts.squareX k)
    · intro k;exact (same _ (by have := k.isLt;omega)).trans (facts.result k)
  · intro j
    obtain ⟨v,ok,eqn⟩ := prior.squareCalls j
    exact ⟨v,ok,fun k h => (read (j,2) k h).trans (eqn k h)⟩

/-- Install every selected addition and its three children in one packed
assignment, including every physical copy lane between the four. -/
theorem AdditionPlacement.install {C n} {g : AdditionGroups C} {inv : SiteIndex n → Nat} {ix}
    (layout : AdditionPlacement g inv ix) {pub : Witness C.publicWords} (old : Witness C.numWords)
    (oldPublic : C.toInstance.PublicHolds pub old) (words : checkWords C.numWords C.publicWords C.groups.toList)
    (p q : Fin n → Point) (hp : ∀ j, (p j).onCurve) (hq : ∀ j, (q j).onCurve) :
    ∃ W : Witness C.numWords, C.toInstance.PublicHolds pub W ∧ PlacedAdditions g inv ix p q W ∧
      ∀ h∈C.groups.toList, ∀ i<h.invocations, (∀ s, frameKey g inv s ≠ (h.wordBase,i)) →
        ∀ k≤64*h.body.usedWords, h.pinVal W i k=h.pinVal old i k := by
  let program := fun j => localProgram g (hp j) (hq j)
  let v := fun s : SiteIndex n => (program s.1).choose s.2
  obtain ⟨W,pubOK,read,preserved⟩ := installBatch old oldPublic words (siteList n) siteMem
    (fun s => (g.atRole s.2).group) inv v (fun s => (g.atRole s.2).member) layout.active
    layout.unique (fun s => (program s.1).choose_spec.1 s.2)
  have buses j := placeBuses layout W j ((program j).choose_spec.2.2.2.1) (fun r => read (j,r))
  refine ⟨W,pubOK,⟨?_,?_,buses,fun j => physicalBuses layout W j (buses j),?_⟩,preserved⟩
  · intro s eqn
    have bounds := layout.bounds s.2
    rw [localEq bounds (read s) .a,localEq bounds (read s) .b,localEq bounds (read s) .c]
    exact (program s.1).choose_spec.2.1 s.2 eqn
  · intro j
    have same := read (j,0)
    change ∀ k, k≤64*g.parent.member.group.body.usedWords → _ at same
    have facts := (program j).choose_spec.2.2.1
    have range := layout.callerSpace
    constructor
    · intro k; exact (same _ (by have := k.isLt;omega)).trans (facts.left k)
    · intro k; exact (same _ (by have := k.isLt;omega)).trans (facts.right k)
    · intro k; exact (same _ (by have := k.isLt;omega)).trans (facts.squareX k)
    · intro k; exact (same _ (by have := k.isLt;omega)).trans (facts.result k)
  · intro j
    exact ⟨v (j,2),(program j).choose_spec.2.2.2.2,read (j,2)⟩

end Ironwood.R1CS.Circuit.JoinSplit.PointFrame
