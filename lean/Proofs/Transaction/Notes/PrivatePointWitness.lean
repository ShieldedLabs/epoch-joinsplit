import Proofs.Transaction.Notes.PrivatePointGuard
import Proofs.Curve.Addition.Chord.SlopeWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.PrivatePoint
open RecoveryJoinSplit PointSelectors PointFrame PackedAdder Reduction
open PointAddition (F)
local instance : NeZero baseModulus := ⟨by decide⟩

structure Products (s : Site) (p : Point) (w : Nat → Bool) : Prop where
  xx : Reads w s.xx ((coords p).1*(coords p).1)
  cube : Reads w s.cube ((coords p).1*(coords p).1*(coords p).1)
  yy : Reads w s.yy ((coords p).2*(coords p).2)

/-- Construct the caller's entire private affine-validation block, including
the three canonical arithmetic returns and the finite-only curve equality. -/
theorem complete {site : Site} {body : ChipBody} (wr : Writer site body) (w : Nat → Bool) (one : w 0=true)
    {p : Point} (raw : Valid site w p) (prior : ∀ z, Agree (site.x+512) w z → PrefixHolds body z site.gate) :
    ∃ u, Agree (site.x+512) w u ∧ ∀ z, Agree (site.x+3066) u z →
      PrefixHolds body z (site.plusGate+1023) ∧ Products site p z := by
  let x := (coords p).1
  let y := (coords p).2
  let cube := x*x*x
  obtain ⟨v,k0,early⟩ := guard wr w one raw prior
  let a := install v site.xx (x*x).val
  let b := install a site.cube cube.val
  have kv : Agree site.xx v a := install_keep v site.xx (x*x).val
  have ka : Agree site.cube a b := install_keep a site.cube cube.val
  have since : Agree (site.x+512) w b := agree_trans k0 (agree_trans (agree_lower kv (by dsimp [Site.xx];omega))
    (agree_lower ka (by dsimp [Site.cube];omega)))
  have cv : Reads b site.cube cube := installField cube (z:=b) (fun _ _ => rfl)
  have shape := wr.shape
  simp only [Site.check,Bool.and_eq_true,and_assoc] at shape
  obtain ⟨_,_,_,_,_,_,plus,compare⟩ := shape
  obtain ⟨c,kc,middle⟩ := FieldAdd.completeLiteral (s:=site.x+2043) (by simpa only [Site.rhs,Nat.add_assoc] using plus)
    (by decide : baseModulus≤2^255) b ((since 0 (by omega)).symm.trans one) (by dsimp [Site.cube];omega)
    cube.val cv (ZMod.val_lt cube) (by decide : 5<baseModulus)
  let u := install c site.yy (y*y).val
  have kd : Agree site.yy c u := install_keep c site.yy (y*y).val
  refine ⟨u,agree_trans since (agree_trans (agree_lower kc (by omega)) (agree_lower kd (by dsimp [Site.yy];omega))),fun z ext => ?_⟩
  have after : Agree site.yy c z := agree_trans kd (agree_lower ext (by dsimp [Site.yy];omega))
  have afterB : Agree (site.x+2043) b z := agree_trans kc (agree_lower after (by dsimp [Site.yy];omega))
  have afterA : Agree site.cube a z := agree_trans ka (agree_lower afterB (by dsimp [Site.cube];omega))
  have afterV : Agree site.xx v z := agree_trans kv (agree_lower afterA (by dsimp [Site.cube,Site.xx];omega))
  have old := agree_trans k0 (agree_lower afterV (by dsimp [Site.xx];omega))
  have unit := (old 0 (by omega)).symm.trans one
  obtain ⟨guardGates,identity⟩ := early z afterV
  have x2 : Reads z site.xx (x*x) := installField (x*x) (w:=v) (by simpa only [a,Site.xx,Site.cube,Nat.add_assoc,Nat.reduceAdd] using afterA)
  have x3 : Reads z site.cube cube := installField cube (w:=a) (by simpa only [b,Site.cube,Nat.add_assoc,Nat.reduceAdd] using afterB)
  have y2 : Reads z site.yy (y*y) := installField (y*y) (w:=c) (by simpa only [u,Site.yy,Nat.add_assoc,Nat.reduceAdd] using ext)
  obtain ⟨rhs,add⟩ := middle z (by simpa only [Site.yy,Nat.add_assoc] using after)
  have rhsVal : Reads z site.rhs (cube+5) := by
    change (Canonical.value z (site.x+2556)).toNat=(cube.val+5)%baseModulus
    exact rhs
  refine ⟨?_,⟨x2,x3,y2⟩⟩
  intro e he
  by_cases small : e<site.plusGate
  · exact guardGates e small
  by_cases adding : e<site.plusGate+768
  · exact (show site.plusGate+(e-site.plusGate)=e by omega) ▸ add _ (by omega)
  let j := e-(site.plusGate+768)
  have hj : j<255 := by dsimp [j];omega
  have chk := List.all_eq_true.mp compare j (List.mem_range.mpr hj)
  rw [show site.plusGate+768+j=e by dsimp [j];omega] at chk
  apply (gateAt_iff chk z).mpr
  simp only [ResidueMajority.eval_inv z unit,identity,parity,Bool.xor_false,readBit y2 hj,readBit rhsVal hj]
  by_cases id : p=.identity
  · simp [id]
  · have same : y*y=cube+5 := by
      cases p with
      | identity => exact False.elim (id rfl)
      | affine ax ay => exact raw.onCurve
    simp [id,same]

end Ironwood.R1CS.Circuit.JoinSplit.PrivatePoint
