import Proofs.Hash.Poseidon.Parent.Returns

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof.PermutationParent
open Matrix PackedAdder PointFrame Reduction
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩


def entering (s : Schedule) (x y : F) (i : Fin 64) : V :=
  (s.round i).enter *ᵥ optimizedPrefix s (initial x y) i.val i.isLt.le

structure Feed {d s atPin} (l : Layout d s atPin) (i : Fin 64) where
  source : Fin 3 → Source
  correct : ∀ {x y w}, Frame l x y w → ∀ j, (source j).read w=(entering s x y i j).val

def Feed.initial {d s atPin} (l : Layout d s atPin) (id : (s.round 0).enter=1) : Feed l 0 :=
  ⟨initialSources,by
    intro x y w frame j
    have eqn : entering s x y 0=PoseidonProof.initial x y := by simp [entering,id,optimizedPrefix]
    rw [eqn]
    fin_cases j
    · exact frame.words.first
    · exact frame.words.second
    · rfl⟩

def Feed.forward {d s atPin} (l : Layout d s atPin) (i : Fin 63) (id : (s.round i.succ).enter=1) : Feed l i.succ :=
  ⟨fun j => .pin (atPin i.castSucc+255*j.val),by
    intro x y w frame j
    simpa only [Reads,natAt,afterRound,Fin.val_castSucc,Fin.val_succ,Source.read,entering,id,one_mulVec] using frame.words.states i.castSucc j⟩

def Change.source {d s atPin i e} (c : Change d s atPin i e) (j : Fin 3) : Source :=
  .pin (((changeOps c.b).foldl Cursor.next (changePins (atPin i.castSucc) e c.child)).regs[changeReg j]!)

def Feed.changed {d s atPin} (l : Layout d s atPin) {i e} (c : Change d s atPin i e)
    (get : ∀ {x y w}, Frame l x y w → c.Correct x y w) : Feed l i.succ :=
  ⟨c.source,by
    intro x y w frame j
    have h := (get frame).result j
    simpa only [Reads,natAt,Fin.val_succ,Fin.val_castSucc,Change.source,Source.read,entering,←c.matrix,afterRound] using h⟩

def feed? {d s atPin} (l : Layout d s atPin) (i : Fin 64) : Option (Feed l i) := do
  if zero : i=0 then
    if id : (s.round 0).enter=1 then return zero.symm ▸ Feed.initial l id else none
  else if id : (s.round i).enter=1 then
    let prev : Fin 63 := ⟨i.val-1,by have := i.isLt;omega⟩
    have eqn : prev.succ=i := Fin.ext (by have n : i.val≠0 := fun h => zero (Fin.ext h); dsimp [prev];omega)
    return eqn ▸ Feed.forward l prev (eqn ▸ id)
  else
    match he : l.changes with
    | .identity => none
    | .pair early late _ =>
      if first : i=(3 : Fin 63).succ then return first.symm ▸ Feed.changed l early (fun frame => by
        have h := frame.changes;rw [he] at h;exact h.1)
      else if last : i=(59 : Fin 63).succ then return last.symm ▸ Feed.changed l late (fun frame => by
        have h := frame.changes;rw [he] at h;exact h.2)
      else none

def SourceBound (cap : Nat) : Source → Bool
  | .literal _ => true
  | .pin p => decide (p+255≤cap+1)

theorem Feed.read {d s atPin i x y w z} {l : Layout d s atPin} (f : Feed l i) (frame : Frame l x y w)
    (keep : ∀ p≤64*d.body.usedWords,z p=w p) (j : Fin 3) (bound : SourceBound (64*d.body.usedWords) (f.source j)) :
    (f.source j).read z=(entering s x y i j).val := by
  have old := f.correct frame j
  cases eqn : f.source j with
  | literal v => simpa only [eqn,Source.read] using old
  | pin p =>
    rw [eqn] at bound old
    have le : p+255≤64*d.body.usedWords+1 := of_decide_eq_true bound
    exact ResidueIdentity.preserveWord (pin:=64*d.body.usedWords+1) (fun t ht => (keep _ (by omega)).symm) le |>.trans old

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof.PermutationParent
