import Privacy.Points

/-! One suffix per OOD point, checked when the point arrives. Projection
drops leading coordinates, so the same suffix covers subsequent uses. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.OOD
open Fold
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def width (i : ℕ) := if i < 4 then 9 else if i < 8 then 5 else 2

abbrev CheckIndex := Σ i : Fin 13, Fin (entry i + fresh i) × Fin (width i)

theorem checks : Fintype.card CheckIndex = 340 := by
  simp only [CheckIndex,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  decide +kernel

private def stop (i j : ℕ) :=
  if j < entry i then anchorEnd i j else freshEnd i (j - entry i)

private theorem inBounds (i : Fin 13) :
    ∀ j : Fin (entry i + fresh i), stop i j ≤ count := by
  fin_cases i <;> decide +kernel

def checked (v : CheckIndex) : Fin count :=
  ⟨stop v.1 v.2.1 - (v.2.2.val+1), by
    have := inBounds v.1 v.2.1
    have : 0 < count := by decide
    omega⟩

private def owner (a : Origin) := if a.anchor then start a.fromFold else a.fromFold
private def number (a : Origin) := if a.anchor then a.point else entry a.fromFold + a.point

/-- Each use of a probe needs at most the suffix checked at its origin.
This includes the probes inherited across both changes of basis. -/
private theorem covers (i : Fin 13) :
    ∀ j : Probe i, let a := origin i j
    owner a < 13 ∧ number a < entry (owner a) + fresh (owner a) ∧
      stop (owner a) (number a) = a.stop ∧ 19-i.val ≤ (recovery i).bits + width (owner a) := by
  fin_cases i <;> decide +kernel

theorem highOfChecks {z : Draws count} (ok : ∀ j, Draws.ordinary z (checked j) ≠ 1) :
    High z := by
  intro i j k lo
  let a := origin i j
  obtain ⟨hi,hj,eq,fit⟩ := covers i j
  let v : CheckIndex := ⟨⟨owner a,hi⟩,⟨number a,hj⟩,⟨19-i.val-k.val-1,by
    change 19-i.val-k.val-1 < width (owner a)
    change 19-i.val ≤ (recovery i).bits + width (owner a) at fit
    omega⟩⟩
  have same : (checked v).val = a.stop - (19-i.val-k.val) := by
    change stop (owner a) (number a) - (19-i.val-k.val-1+1) = _
    rw [show stop (owner a) (number a) = a.stop from eq]
    congr 1
    omega
  change draws z (a.stop - (19-i.val-k.val)) ≠ 1
  rw [← same,draws,stream,dite_eq_left (checked v).isLt]
  exact ok v

end Ironwood.Privacy.RS.Query.OOD
