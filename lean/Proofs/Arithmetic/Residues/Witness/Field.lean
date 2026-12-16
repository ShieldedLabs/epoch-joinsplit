import Proofs.Arithmetic.Residues.Blocks

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction ResidueFold PastaResidues

def Leaf.exactValue (l : Leaf) (w : Witness) := l.lhs w=l.rhs w

def leafBlock (b : ChipBody) (a : Address) (l : Leaf) (mode : Wrap) (k : Nat) :
    Option (Block b a (fun w => Nat.ModEq (modulusNat mode k)
      (2^(doubled mode l)*l.lhs w) (2^(doubled mode l)*l.rhs w)) (fun _ => True)) := do
  let ⟨s,ok⟩ ← l.construction mode b k a.1 a.2
  if bounds : a.2≤s.endPin mode ∧ a.1≤s.endGate mode k then
    return ⟨(s.endGate mode k,s.endPin mode),bounds.1,by
      intro w unit pre
      obtain ⟨v,keep,gates⟩ := l.complete ok w unit (pre w (fun _ _ => rfl))
      exact ⟨v,keep,fun z ext => ⟨fun i lo hi => (show a.1+(i-a.1)=i by omega) ▸ gates z ext _ (by omega),trivial⟩⟩⟩
  else none

def lowBlock (b : ChipBody) (a : Address) (l : Leaf) (s : Schedule) :
    Option (Block b a l.exactValue (fun _ => True)) := do
  let d := doubled .trunc l
  let k := s.low+d
  let cut := fun x : Span => {x with bits := k}
  if bounds : l.spans.all (fun x => k≤x.bits) then
    let block ← leafBlock b a (l.translate cut) .trunc k
    return block.refine _ _ (by
      intro w exactValue
      have congr := l.translateCongr cut (2^s.low) w (by
        intro x hx
        exact (x.truncate w (of_decide_eq_true (List.all_eq_true.mp bounds x hx))).of_dvd
          (Nat.pow_dvd_pow 2 (by dsimp [k];omega)))
      have modEq := congr.1.symm.trans (exactValue ▸ congr.2)
      have scaled := modEq.mul_left' (2^d)
      simpa only [modulusNat,k,Nat.pow_add,doubled_translate,mul_comm (2^d) (2^s.low)] using scaled)
      (fun _ _ _ => trivial)
  else none

def signedBlock (b : ChipBody) (a : Address) (l : Leaf) (s : Schedule) (j : Nat) (sign : Bool) :
    Option (Block b a (fun z => l.exactValue z ∧ treeFacts s j l.spans z) (fun _ => True)) := do
  let replace := fun x => ((s.tree j x).getD default).span sign
  let mode := if sign then Wrap.nega else Wrap.cyclic
  let block ← leafBlock b a (l.translate replace) mode j
  return block.refine _ _ (by
    intro w pre
    have rel := l.translateCongr replace (pairModulus j sign) w (fun x hx => pre.2 x hx sign)
    have eqn := rel.1.symm.trans (pre.1 ▸ rel.2)
    cases sign <;> simpa [mode,doubled,modulusNat,pairModulus] using eqn)
    (fun _ _ _ => trivial)

def groupBlock (b : ChipBody) (a : Address) (l : Leaf) (s : Schedule) (j : Nat) :
    Option (Block b a l.exactValue (fun _ => True)) := do
  if pos : 0<a.2 then
    let trees ← makeTrees b a s j l.spans
    let checkedTrees := trees.refine l.exactValue (treeFacts s j l.spans) (fun _ _ => trivial) (fun _ _ facts => facts)
    let neg ← signedBlock b checkedTrees.stop l s j true
    let cyc ← signedBlock b neg.stop l s j false
    let both := neg.thenDo (cyc.refine _ _ (fun _ h => h.1) (fun _ _ _ => trivial))
      (pos.trans_le checkedTrees.pins)
    return checkedTrees.thenDo both pos
  else none

def manyGroups (b : ChipBody) (a : Address) (l : Leaf) (s : Schedule) :
    List Nat → Option (Block b a l.exactValue (fun _ => True))
  | [] => some ((Block.pass b a l.exactValue).refine _ _ (fun _ h => h) (fun _ _ _ => trivial))
  | j::js => do
    if pos : 0<a.2 then
      let head ← groupBlock b a l s j
      let rest ← manyGroups b head.stop l s js
      return head.thenDo (rest.refine _ _ (fun _ h => h.1) (fun _ _ _ => trivial)) pos
    else none

def Leaf.validInput (l : Leaf) (w : Witness) := l.exactValue w ∧ l.remainder.read w<pallas

def fieldBlocks (b : ChipBody) (l : Leaf) (s : Schedule) :
    Option (Block b (s.canonicalGate,s.canonicalPin) l.validInput (fun _ => True)) := do
  if ok : 0<s.canonicalPin ∧ l.remainder.bits=255 ∧ l.remainder.pin+255≤s.canonicalPin ∧
      ResidueCanonical.check b s.canonicalGate l.remainder.pin s.canonicalPin then
    let canonical : Block b (s.canonicalGate,s.canonicalPin) l.validInput (fun _ => True) := {
      stop := (s.canonicalGate+254,s.canonicalPin+125)
      pins := Nat.le_add_right ..
      run := by
        intro w unit input
        have value := (input w (fun _ _ => rfl)).2
        change ResidueSplit.word w _ _ < _ at value
        rw [ok.2.1] at value
        obtain ⟨v,kv,holds⟩ := ResidueCanonical.complete ok.2.2.2 w unit ok.2.2.1 value
        exact ⟨v,kv,fun z ext => ⟨fun i lo hi =>
          (show s.canonicalGate+(i-s.canonicalGate)=i by omega) ▸ holds z ext _ (by omega),trivial⟩⟩ }
    let low ← lowBlock b canonical.stop l s
    let tail ← manyGroups b low.stop l s widths
    let remaining := low.thenDo (tail.refine _ _ (fun _ h => h.1) (fun _ _ _ => trivial)) (ok.1.trans_le canonical.pins)
    return canonical.thenDo (remaining.refine _ _ (fun _ h => h.1.1) (fun _ _ _ => trivial)) ok.1
  else none

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
