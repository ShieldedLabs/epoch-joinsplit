import Proofs.Transaction.Keys.ParentData
import Proofs.Transaction.Keys.GuardWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyParent
open RecoveryJoinSplit HashBased PackedAdder Reduction

def clear (l : Layout) (pin size : Nat) := (List.finRange 18).all fun i =>
  decide ((region l i).start+(region l i).width≤pin ∨ pin+size≤(region l i).start)

private theorem Values.keep {l s t w z} (inputs : Values l s t w) {pin size} (apart : clear l pin size)
    (fixedPins : ∀ p, p<pin ∨ pin+size≤p → z p=w p) : Values l s t z := by
  intro i k hk
  have split := of_decide_eq_true (List.all_eq_true.mp apart i (List.mem_finRange i))
  exact (fixedPins _ (by rcases split with h|h <;> omega)).trans (inputs i k hk)

def returnPin (l : Layout) (i : Fin 4) := match i.val with
  | 0 => 1024
  | 1 => 2561
  | 2 => l.externalIvk
  | _ => l.internalIvk

def resultBus (l : Layout) := Array.ofFn fun i : Fin 1020 => #[returnPin l (Fin.ofNat 4 (i.val/255))+i.val%255]

structure Checked (d : ChipDef) (l : Layout) where
  auth : KeyGuard.Checked d.body 0 1024 510 1534
  external : KeyGuard.Checked d.body 510 l.externalIvk 255 (l.externalIvk+510)
  internal : KeyGuard.Checked d.body 765 l.internalIvk 255 (l.internalIvk+510)
  sorted : 2043≤l.externalIvk+510 ∧ l.externalIvk+510+254≤l.internalIvk+510
  dataBounds : BusWriter.valid (region l) (64*d.body.usedWords)
  clearAuth : clear l 1534 509
  clearExt : clear l (l.externalIvk+510) 254
  clearInt : clear l (l.internalIvk+510) 254
  tail : (List.range (64*d.body.packets-1020)).all fun j => gateAt d.body (1020+j) [] [] []
  abi : d.output=resultBus l

def check? (d : ChipDef) (l : Layout) : Option (Checked d l) := do
  let a ← KeyGuard.check? d.body 0 1024 510 1534
  let e ← KeyGuard.check? d.body 510 l.externalIvk 255 (l.externalIvk+510)
  let i ← KeyGuard.check? d.body 765 l.internalIvk 255 (l.internalIvk+510)
  if h : (2043≤l.externalIvk+510 ∧ l.externalIvk+510+254≤l.internalIvk+510) ∧
      BusWriter.valid (region l) (64*d.body.usedWords)=true ∧ clear l 1534 509=true ∧
      clear l (l.externalIvk+510) 254=true ∧ clear l (l.internalIvk+510) 254=true ∧
      (List.range (64*d.body.packets-1020)).all (fun j => gateAt d.body (1020+j) [] [] [])=true ∧
      d.output=resultBus l then
    return ⟨a,e,i,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  else none

/-- Complete the three actual nonzero trees from the independent key-validity
condition while keeping the seed, eight PRF values and returned keys intact. -/
theorem complete {d l} (c : Checked d l) {s t} (opening : transferRules Orchard.parameters s t) (old : Nat → Bool)
    (one : old 0=true) : ∃ z, z 0=true ∧ d.body.LocalHolds z ∧ Values l s t z := by
  let w := BusWriter.write (region l) (data s t) old
  have unit : w 0=true := (BusWriter.unit c.dataBounds ..).trans one
  have args : Values l s t w := fun i k hk => BusWriter.atBit c.dataBounds _ _ i k hk
  obtain ⟨a,keepA,doneA⟩ := KeyGuard.complete c.auth w unit (args.nonzero opening).1 (fun _ _ _ he => by omega)
  have first := args.keep c.clearAuth keepA
  have unitA := (keepA 0 (.inl (by decide))).trans unit
  obtain ⟨e,keepE,doneE⟩ := KeyGuard.complete c.external a unitA (first.nonzero opening).2.1
    (fun z agree => doneA z (agree_lower agree c.sorted.1))
  have second := first.keep c.clearExt keepE
  have unitE := (keepE 0 (.inl (by omega))).trans unitA
  obtain ⟨z,keepZ,doneZ⟩ := KeyGuard.complete c.internal e unitE (second.nonzero opening).2.2
    (fun z agree => doneE z (agree_lower agree c.sorted.2))
  refine ⟨z,(keepZ 0 (.inl (by omega))).trans unitE,fun g => ?_,second.keep c.clearInt keepZ⟩
  by_cases core : g.val<1020
  · exact doneZ z (fun _ _ => rfl) g.val core
  · have gate := List.all_eq_true.mp c.tail (g.val-1020) (List.mem_range.mpr (by have := g.isLt;omega))
    rw [show 1020+(g.val-1020)=g.val by omega] at gate
    exact (gateAt_iff gate z).mpr rfl

def keyWord (k : Keys) (i : Fin 4) := match i.val with
  | 0 => k.authorizationPoint.extract
  | 1 => k.nk
  | 2 => k.externalIvk
  | _ => k.internalIvk

attribute [local irreducible] keys Orchard.parameters expandSeed TransferPrf.material

theorem akBit (p : Point) (k : Fin 255) :
    PointFrame.coordBit (PointAddition.coordinates p) (Fin.ofNat 510 k.val)=p.extract.val.testBit k.val := by
  have lo : k.val<510 := by omega
  cases p with
  | identity =>
    change (if (Fin.ofNat 510 k.val).val<255 then _ else _)=(0:Nat).testBit k.val
    simp [Fin.ofNat,Nat.mod_eq_of_lt lo,k.isLt,PointAddition.coordinates]
  | affine x y =>
    simp only [PointFrame.coordBit,PointAddition.coordinates,Fin.ofNat,Nat.mod_eq_of_lt lo,ite_eq_left k.isLt]
    rfl

/-- The 1020-bit key output is the exact four fields specified by the
Recovery spending-key derivation. -/
theorem Values.returned {d l} (c : Checked d l) {s t w} (v : Values l s t w) (i : Fin 4) (k : Fin 255) :
    parity w (d.output[255*i.val+k.val]?.getD #[]).toList =
      (keyWord (keys Orchard.parameters t.spendingKey) i).val.testBit k.val := by
  rw [c.abi,resultBus,Array.getElem?_ofFn,dite_eq_left (by omega : 255*i.val+k.val<1020)]
  have div : (255*i.val+k.val)/255=i.val := by omega
  have md : (255*i.val+k.val)%255=k.val := by omega
  change (w (returnPin l (Fin.ofNat 4 ((255*i.val+k.val)/255))+(255*i.val+k.val)%255) ^^ false)=_
  rw [Bool.xor_false,div,md,Fin.ofNat_val_eq_self]
  fin_cases i
  · exact (v 3 k.val (by change k.val<510;omega)).trans (akBit _ k)
  · have val := v 5 k.val k.isLt
    change w (2561+k.val)=(keys Orchard.parameters t.spendingKey).nk.val.testBit k.val
    change w (2561+k.val)=(TransferPrf.reduced (TransferPrf.material s t (.key 1)) (.key 1)).testBit k.val at val
    unfold TransferPrf.material at val
    unfold keys
    exact val
  · exact v 10 k.val k.isLt
  · exact v 11 k.val k.isLt

end Ironwood.R1CS.Circuit.JoinSplit.KeyParent
