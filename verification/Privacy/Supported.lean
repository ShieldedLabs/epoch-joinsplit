import Privacy.CheckedLayout
import Boundary.Witness

/-! Given any satisfying witness generator, the checked circuit and
allocation supply a supported assignment for honest replay. -/
noncomputable section
namespace Ironwood.Boundary.Placement.Checked
open Ironwood.Composition Ironwood.Privacy Ironwood.Inner DriftLab

variable {z : Ironwood.Privacy.Mask.Profile} (p : Checked z)

theorem supported {n : ℕ} (w : Ironwood.R1CS.Witness n) :
    Bridge.Supported p.layout (Frobenius.pack gf128TraceBasis (unpackWords (trim p.data w))) := by
  intro i hi absent
  have missing : p.entry i.val = N := by simpa [layout] using absent
  unfold Frobenius.pack
  apply Finset.sum_eq_zero
  intro j _
  let k := (finProdFinEquiv (i,j)).val/64
  have pair : k/2 = i.val := by
    change (j.val + 128*i.val)/64/2 = i.val
    omega
  have high : ¬ k < 26 := by omega
  have off : live p.data k = false := by
    change p.data.getD i.val pairs = pairs at missing
    simp [live,high,pair,missing]
  have zero : unpackWords (trim p.data w) (finProdFinEquiv (i,j)) = false := by
    change (trim p.data w).bit k _ = false
    simp [Ironwood.R1CS.Witness.bit,trim,off]
  simp [zero,DriftLab.R1CS.bit]

end Ironwood.Boundary.Placement.Checked
