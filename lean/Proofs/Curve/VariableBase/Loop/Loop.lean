import Proofs.Curve.VariableBase.Loop.Digit

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four.Loop
open PointFrame PositionalPorts PoseidonProof
open RecoveryJoinSplit.PallasGroup (G forget)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192
attribute [local irreducible] PointAt Canonical.value

def accPin : Nat → Nat | 0 => 27863 | n+1 => 29393+1275*n

def Step (C : ChipCircuit) (g : ChipGroup) (inv i : Nat) := Global C fun W =>
  ∀ p n : G, Table (g.pinVal W inv) p n →
    PointAt (g.pinVal W inv) (accPin i) (forget (FourWindows.partialSum p n (g.pinVal W inv) i)) →
    PointAt (g.pinVal W inv) (accPin (i+1)) (forget (FourWindows.partialSum p n (g.pinVal W inv) (i+1)))

def step {C} (o : Ops C) (g : ChipGroup) (inv : Nat) (i : Fin 64) : Option (PLift (Step C g inv i)) := do
  let t := 28628+1275*i.val
  let d ← o.atPin inv t
  let a ← o.atPin inv (accPin (i.val+1))
  let pick ← digit o g inv (63-i.val) d
  let add ← FourAdd.invocation o.ix o.fx o.doubleAdd o.mul (o.fields "jsDoubleAdd" a.childIndex)
    g inv (accPin i.val) t (t+510) a
  if h : d.site.retPin=t ∧ a.site.retPin=accPin (i.val+1) then
    return ⟨by
      intro pub W sat layout p n table acc
      have term := pick.down sat layout p n table
      rw [h.1] at term
      have res := add.down sat layout _ _ acc term.1 term.2
      rw [h.2,←FourWindows.step p n _ i.isLt] at res
      exact res⟩
  else none

def run {C} (o : Ops C) (g : ChipGroup) (inv : Nat) : Option (PLift (Global C fun W =>
    ∀ p n : G, Table (g.pinVal W inv) p n → PointAt (g.pinVal W inv) 109718 (forget (FourWindows.partialSum p n (g.pinVal W inv) 64)))) := do
  let raw ← o.atPin inv 27863
  let top ← digit o g inv 64 raw
  let advance := step o g inv
  if h : raw.site.retPin=27863 ∧ (List.finRange 64).all (fun n => (advance n).isSome) then
    return ⟨by
      intro pub W sat layout p n table
      have go (i : Nat) (hi : i≤64) : PointAt (g.pinVal W inv) (accPin i)
          (forget (FourWindows.partialSum p n (g.pinVal W inv) i)) := by
        induction i with
        | zero =>
          have init := (top.down sat layout p n table).1
          rw [h.1,←FourWindows.start p n _] at init
          exact init
        | succ i ih =>
          let j : Fin 64 := ⟨i,by omega⟩
          exact ((advance j).get (List.all_eq_true.mp h.2 _ (List.mem_finRange _))).down
            sat layout p n table (ih (by omega))
      exact go 64 (by decide)⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four.Loop
