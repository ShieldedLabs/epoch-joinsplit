import Privacy.Pencils

/-! Numerical premises of the local rank proof, for the Recovery sender.
Fold numbers run forward. The schedule indexes points by remaining depth. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Concrete Crossing DriftLab.Binary Ironwood.Coding

structure Fold where
  prefixSize : ℕ
  width : ℕ
  lanes : ℕ
  low : ℕ
  probes : ℕ

namespace Fold

/-- Reserve three lanes on entry. The next low degrees absorb inherited
RS readings. On later folds reserve one such degree even if no pair survives. -/
private def atStage (s : Outer.Schedule) (carried extra offset m : ℕ) : Fold :=
  let n := s.shape.depth - (offset+1)
  let w := 2^n
  let h := if offset = 0 then extra else min 1 extra
  let incoming := if offset = 0 then carried else s.shape.fresh (n+1)
  ⟨m,w,if offset = 0 then w-3 else w,s.queries+h,incoming+s.shape.anchors+s.shape.fresh n⟩

def recovery (i : Fin 13) : Fold :=
  let m := Mask.count (12-i.val)
  if i.val < 4 then atStage S₁ 0 0 i.val m
  else if i.val < 8 then atStage S₂ (S₁.shape.anchors + S₁.shape.fresh 0) 12 (i.val-4) m
  else atStage S₃ (S₂.shape.anchors + S₂.shape.fresh 0) 3 (i.val-8) m

variable (s : Fold)

def bits := Nat.log2 (s.prefixSize-1) + 1
def forms := s.probes + 2
def free := (s.prefixSize / s.width - s.low) * s.lanes
def size := s.probes * s.bits + 2 * s.free
def address (j : Fin s.free) := (s.low + j.val / s.lanes) * s.width + j.val % s.lanes
def pivot (j : Fin s.free) : Bits s.bits := fun i => (s.address j).testBit i.val

def cutoff := s.low * s.width
private def decode (k : ℕ) := (k / s.width - s.low) * s.lanes + k % s.width

/-- Each pivot lies strictly above all allowed corrections. Decoding its
position recovers the column number, so the pivot positions are distinct. -/
def Valid : Prop :=
  s.bits ≤ 10 ∧ s.forms ≤ 38 ∧ s.forms + 1 ≤ s.free ∧ 0 < s.size ∧ s.size ≤ 512 ∧
  s.prefixSize ≤ 2^s.bits ∧
  (∀ j, s.cutoff ≤ s.address j ∧ s.address j < s.prefixSize ∧ s.decode (s.address j) = j.val) ∧
  ∀ i : Fin s.bits, (∃ j, s.pivot j i = false) ∧ (∃ j, s.pivot j i = true)

instance : Decidable s.Valid := by unfold Valid; infer_instance

set_option maxHeartbeats 4000000 in
theorem valid (i : Fin 13) : (recovery i).Valid := by
  fin_cases i <;> decide +kernel

private theorem binary {b m : ℕ} (fit : m < 2^b) :
    (index b (fun i => m.testBit i.val)).val = m := by
  induction b generalizing m with
  | zero =>
    have h := (index 0 (fun i => m.testBit i.val)).isLt
    simp only [pow_zero] at h fit
    omega
  | succ b ih =>
    have e : (fun i : Fin (b+1) => m.testBit i.val) =
        Fin.cons (m.testBit 0) (fun i => (m/2).testBit i.val) := by
      funext i
      cases i using Fin.cases <;> simp [Nat.testBit_succ]
    rw [pow_succ] at fit
    rw [e,Ironwood.Commitment.Address.cons_index,ih (by omega),Nat.testBit_zero]
    simp
    split <;> omega

theorem pivot_index (h : s.Valid) (j : Fin s.free) :
    (index s.bits (s.pivot j)).val = s.address j := by
  obtain ⟨_,_,_,_,_,size,inside,_⟩ := h
  exact binary ((inside j).2.1.trans_le size)

/-- The caller only supplies the lower coefficients. They can depend
on the sampled positions. The leading ones and all zeros are fixed. -/
abbrev Corrections := Fin s.free → Fin s.cutoff → F

def directions (h : s.Valid) (c : s.Corrections) : Directions s.pivot := by
  let entry := fun (j : Fin s.free) (u : Bits s.bits) =>
    if lo : (index s.bits u).val < s.cutoff then c j ⟨_,lo⟩
    else if (index s.bits u).val = s.address j then (1 : F) else 0
  have select (j k : Fin s.free) : entry k (s.pivot j) = if j = k then 1 else 0 := by
    have e := s.pivot_index h j
    obtain ⟨_,_,_,_,_,_,inside,_⟩ := h
    have inj : Function.Injective s.address := fun a b e => Fin.ext
      ((inside a).2.2.symm.trans ((congrArg s.decode e).trans (inside b).2.2))
    simp only [entry,e,dite_eq_right (Nat.not_lt.mpr (inside j).1),inj.eq_iff]
  refine ⟨entry,fun j => ⟨by simp [select],?_⟩,select⟩
  intro u nz
  change (index s.bits u).val ≤ (index s.bits (s.pivot j)).val
  rw [s.pivot_index h]
  obtain ⟨_,_,_,_,_,_,inside,_⟩ := h
  by_contra! gt
  exact nz (by simp [entry, Nat.not_lt.mpr ((inside j).1.trans gt.le),gt.ne'])

theorem size_bound (h : s.Valid) : s.size ≤ 512 := by
  obtain ⟨_,_,_,_,small,_⟩ := h
  exact small

variable {s}

/-- OOD readings followed by the two free sumcheck forms. -/
def equations (h : s.Valid) (w : Directions s.pivot) (j : Fin s.forms) : Form s.free :=
  if j.val < s.probes then ood w h.1 (by
    obtain ⟨_,_,_,_,_,_,_,both⟩ := h
    intro i
    obtain ⟨⟨u,a⟩,⟨v,b⟩⟩ := both i
    exact ⟨u,v,a,b⟩)
  else linear (by have := h.2.2.1; unfold forms at this; omega)

/-- In this order the first sumcheck form recovers its pivots before
the second uses them. There are no unused independent scalars. -/
def slots (h : s.Valid) (w : Directions s.pivot) :
    Form.Slot (equations h w) ≃ Fin s.size :=
  let t := fun j : Fin s.forms => Fin (equations h w j).width
  let split := (Equiv.sigmaCongrLeft (β := t) finSumFinEquiv).symm.trans
    (Equiv.sumSigmaDistrib (t ∘ finSumFinEquiv))
  let points := (Equiv.sigmaEquivProdOfEquiv (β₁ := fun i : Fin s.probes =>
      t (finSumFinEquiv (.inl i))) (β := Fin s.bits) fun i =>
    finCongr (by simp [equations,i.isLt,ood])).trans finProdFinEquiv
  let weights := (Equiv.sigmaEquivProdOfEquiv (β₁ := fun i : Fin 2 =>
      t (finSumFinEquiv (.inr i))) (β := Fin s.free) fun i =>
    finCongr (by simp [equations,linear])).trans finProdFinEquiv
  split.trans ((Equiv.sumCongr points weights).trans finSumFinEquiv)

def system (h : s.Valid) (w : Directions s.pivot) : Family s.size s.forms s.free :=
  Form.system (equations h w) (slots h w)

def pencils (h : s.Valid) (w : Directions s.pivot) : Pencils (system h w) := by
  obtain ⟨_,rows,room,pos,_⟩ := h
  exact Form.pencils _ _ rows room pos

/-- The Recovery matrix is fixed once the lower coefficients are given. -/
def matrix (i : Fin 13) (c : (recovery i).Corrections) :=
  system (valid i) ((recovery i).directions (valid i) c)

/-- Every fold, every fixed choice of corrections, independent local coins.
The sender must still relate its disclosures and coins to this matrix. -/
theorem rankLoss (i : Fin 13) (c : (recovery i).Corrections) :
    (Drift.Core.Draw.uniform (Input (recovery i).size)).prob (deficient (matrix i c)) ≤
      (2:ℝ)^19 / 2^256 :=
  squared _ (pencils (valid i) ((recovery i).directions (valid i) c)).certificate
    ((recovery i).size_bound (valid i))

end Fold
end Ironwood.Privacy.RS.Query
