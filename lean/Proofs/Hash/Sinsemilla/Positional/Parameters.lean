import Proofs.Curve.Parameters
import Proofs.Hash.Sinsemilla.Lookup

namespace Ironwood.R1CS.Circuit.JoinSplit.ParameterCheck
open RecoveryJoinSplit (Point)
open Function

attribute [local irreducible] powers double pointWord RecoveryJoinSplit.Orchard.parameters

private theorem startEntry (p : RecoveryJoinSplit.Parameters) (q : Point) (n : Nat)
    (hi : n-1 < 109) (d : Fin 1024) :
    (((powers p 109)[n-1]!).map fun t => pointWord ((double^[n] q).add t))[d.val]? =
      some (pointWord ((double^[n] q).add (double^[n-1] (p.sinsemilla d)))) := by
  have e := powerEntry p (n-1) 109 hi d
  cases tab : (powers p 109)[n-1]? with
  | none => simp [tab] at e
  | some t =>
    have h := getElem?_eq_some_iff.mp tab
    obtain ⟨h,ht⟩ := h
    simp only [tab, Option.bind_some] at e
    simp [getElem!_pos, h, ht, e]

private theorem selectStart {α : Type} (a b : Array α) (i : Fin 2) (k : Nat) :
    #[a,b][i.val]?.bind (·[k]?) = (if i.val = 0 then a else b)[k]? := by
  rcases i with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem domainEntry (p : RecoveryJoinSplit.Parameters) (domain : Fin 2) (d : Fin 1024) :
    let n := if domain.val = 0 then 51 else 109
    let q := if domain.val = 0 then p.qIvk else p.qNote
    (positionTables p).2[domain.val]?.bind (·[d.val]?) =
      some (pointWord ((double^[n] q).add (double^[n-1] (p.sinsemilla d)))) := by
  dsimp only
  unfold positionTables
  have pureId {α : Type} (x : α) : (pure x : Id α) = x := rfl
  simp only [Id.run,pureId,selectStart]
  by_cases h : domain.val = 0
  · simp only [ite_eq_left h]
    exact startEntry p p.qIvk 51 (by decide) d
  · simp only [ite_eq_right h]
    exact startEntry p p.qNote 109 (by decide) d

theorem checkedStart {a : Parameters} {width : Nat} (ok : check a width true)
    (domain : Fin 2) (d : Fin 1024) :
    let p := RecoveryJoinSplit.Orchard.parameters
    let n := if domain.val = 0 then 51 else 109
    let q := if domain.val = 0 then p.qIvk else p.qNote
    a.starts[domain.val]?.bind (·[d.val]?) =
      some (pointWord ((double^[n] q).add (double^[n-1] (p.sinsemilla d)))) := by
  rw [(check_iff ..).mp ok]
  exact domainEntry RecoveryJoinSplit.Orchard.parameters domain d

end Ironwood.R1CS.Circuit.JoinSplit.ParameterCheck
