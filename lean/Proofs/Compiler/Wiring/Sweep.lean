import Proofs.Transaction.Membership.Export

/-! One bit per physical lane. A set bit certifies zero parity for the
actual references of that lane. Multiple proofs can set the same bit.
An absent bit never discharges an obligation. -/
namespace Ironwood.R1CS.Circuit.JoinSplit
open Path

abbrev Marks := Array Nat

def Marks.has (a : Marks) (i : Nat) (k : Fin 64) :=
  (a[i]?.getD 0).testBit k.val

def Marks.Sound {C : ChipCircuit} (W : Witness C.numWords) (a : Marks) :=
  ∀ i k, a.has i k → ZeroLane W ⟨i,k⟩

structure Sweep {C : ChipCircuit} (P : Witness C.numWords → Prop) where
  run : Marks → Marks
  sound : ∀ {W a}, P W → Marks.Sound W a → Marks.Sound W (run a)

namespace Sweep
variable {C : ChipCircuit} {P Q : Witness C.numWords → Prop}

def lane {l : CopyLane} : Sweep (C:=C) (fun w => ZeroLane w l) where
  run a := a.modify l.port (· ||| 2^l.lane.val)
  sound := by
    intro W a zero prior i k hit
    simp only [Marks.has,Array.getElem?_modify] at hit
    split at hit
    · subst i
      cases h : a[l.port]? with
      | none => simp [h] at hit
      | some mask =>
        simp only [h,Option.map_some,Option.getD_some,Nat.testBit_or,Nat.testBit_two_pow,
          Bool.or_eq_true,decide_eq_true_eq] at hit
        rcases hit with old | same
        · exact prior _ _ (by simp [Marks.has,h,old])
        · rw [← Fin.ext same]
          exact zero
    · exact prior i k hit

def both (p : Sweep P) (q : Sweep Q) : Sweep (fun w => P w ∧ Q w) where
  run a := q.run (p.run a)
  sound h old := q.sound h.2 (p.sound h.1 old)

def via (f : ∀ {w}, Q w → P w) (p : Sweep P) : Sweep Q where
  run := p.run
  sound h := p.sound (f h)

def also (p q : Sweep P) : Sweep P :=
  via (fun h => And.intro h h) (both p q)

def whenTrue (cond : Prop) [Decidable cond] (p : Sweep P) : Sweep (fun w => cond → P w) where
  run a := if cond then p.run a else a
  sound := by
    intro w a h old
    split
    · exact p.sound (h ‹cond›) old
    · exact old

def members {ι : Type} (xs : List ι) {R : ι → Witness C.numWords → Prop}
    (f : ∀ i, Sweep (R i)) : Sweep (fun w => ∀ i ∈ xs, R i w) where
  run a := xs.foldl (fun b i => (f i).run b) a
  sound := by
    intro W a h old
    induction xs generalizing a with
    | nil => exact old
    | cons i _ ih =>
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) ((f i).sound (h i (by simp)) old)

def each {ι : Type} (xs : List ι) {R : ι → Witness C.numWords → Prop}
    (f : ∀ i, Sweep (R i)) : Sweep (fun w => ∀ i, R i w) :=
  via (fun h i _ => h i) (members xs f)

def bits {n} {R : Fin n → Witness C.numWords → Prop}
    (f : ∀ i, Sweep (R i)) : Sweep (fun w => ∀ i, R i w) :=
  each (List.finRange n) f

def marks (p : Sweep P) := p.run (Array.replicate C.ports.size 0)

theorem covered (p : Sweep P) {w} (ok : P w) : Marks.Sound w p.marks := by
  apply p.sound ok
  intro i k h
  simp only [Marks.has,Array.getElem?_replicate] at h
  split at h <;> simp at h

end Sweep

namespace Marks
variable {C : ChipCircuit} {W : Witness C.numWords} {a : Marks}

/-- An unmarked lane is allowed only when its bit form is empty. -/
def complete (C : ChipCircuit) (a : Marks) : Bool :=
  (List.finRange C.ports.size).all fun i =>
    (List.finRange 64).all fun k => a.has i.val k || C.ports[i].toPacketRow k == #[]

theorem copies (ok : Sound W a) (all : complete C a) :
    ∀ i : Fin C.numPorts, evalPacketRow W (C.toInstance.copy i) = 0#64 := by
  intro i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let k : Fin 64 := ⟨j,hj⟩
  rw [evalPacketRow_getLsbD _ _ k,BitVec.getLsbD_zero]
  change evalBitForm W ((C.ports[i.val]?.getD default).toPacketRow k) = false
  by_cases h : i.val < C.ports.size
  · have hit := List.all_eq_true.mp (List.all_eq_true.mp all ⟨i.val,h⟩ (List.mem_finRange _)) k (List.mem_finRange _)
    rcases Bool.or_eq_true_iff.mp hit with marked | empty
    · exact (ok i.val k marked).2
    have eq : C.ports[i.val].toPacketRow k = #[] := beq_iff_eq.mp empty
    rw [Array.getElem?_eq_getElem h,Option.getD_some,eq]
    rfl
  · rw [Array.getElem?_eq_none (by omega)]
    change evalBitForm W ((⟨#[],#[],0#64⟩ : Port).toPacketRow k) = false
    have empty : (⟨#[],#[],0#64⟩ : Port).toPacketRow k = #[] := by simp [Port.toPacketRow]
    rw [empty]
    rfl

end Marks
end Ironwood.R1CS.Circuit.JoinSplit
