import Ironwood.Online.Backward

/-! The decoder prepares one support per stage and records every
whole-column request. The output vector is indexed by the actual lanes. -/
noncomputable section
namespace Ironwood.Boundary.Inventory
open Drift Binary Ironwood.Outer Inner Online
open scoped Classical
set_option maxRecDepth 4096

structure Batch where
  solves : ℕ
  positions : ℕ
  degreeBelow : ℕ
  deriving DecidableEq, Repr

def stage {s : Schedule} (c : RS.Code s GF128) (w : s.Word GF128)
    (p : Path GF128 s.shape.depth 0) (h : Table GF128 s.shape.m 0) :=
  let v := s.view c.encode w
  let solve := Drift.Coding.Decode.batch (s := s.shape) v c.read p h
  let columns := Vector.ofFn fun i => solve ((Drift.Coding.index s.shape.depth).symm i)
  ((fun j => columns[(Drift.Coding.index s.shape.depth j).val]),
    Batch.mk columns.size s.positions (2^s.shape.m))

theorem stage_eq {s : Schedule} (c : RS.Code s GF128) (w : s.Word GF128)
    (p : Path GF128 s.shape.depth 0) (h : Table GF128 s.shape.m 0) :
    (stage c w p h).1 =
      Drift.Coding.Decode.batch (s := s.shape) (s.view c.encode w) c.read p h := by
  funext j
  simp only [stage, Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

theorem stage_count {s : Schedule} (c : RS.Code s GF128) (w : s.Word GF128)
    (p : Path GF128 s.shape.depth 0) (h : Table GF128 s.shape.m 0) :
    (stage c w p h).2 = ⟨2^s.shape.depth,s.positions,2^s.shape.m⟩ := by
  simp only [stage,Vector.size]

def backward (s : Online.Setup) (z : Exits) (w : Trees) : Table GF128 16 4 × List Batch :=
  let last := stage RS.exitCode w.third z.third z.column
  let middle := stage s.second w.second z.second ((Link.splitColumn GF128 5 7).symm last.1)
  let first := stage s.first w.first z.first ((Link.splitColumn GF128 4 12).symm middle.1)
  (first.1,[last.2,middle.2,first.2])

def batches : List Batch := [⟨32,2^17,128⟩,⟨16,2^18,4096⟩,⟨16,2^20,65536⟩]

theorem backward_eq (s : Online.Setup) (z : Exits) (w : Trees) :
    (backward s z w).1 = Online.backward s z w := by
  dsimp only [backward]
  erw [stage_eq,stage_eq,stage_eq]
  rfl

theorem backward_count (s : Online.Setup) (z : Exits) (w : Trees) :
    (backward s z w).2 = batches := by
  dsimp only [backward]
  erw [stage_count,stage_count,stage_count]
  rfl
end Ironwood.Boundary.Inventory
