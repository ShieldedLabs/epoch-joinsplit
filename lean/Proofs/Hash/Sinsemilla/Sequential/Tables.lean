import Proofs.Compiler.Witness.Index
import Proofs.Hash.Sinsemilla.Sequential.Lookup
import Proofs.Hash.Sinsemilla.Sequential.Frame
import Proofs.Hash.Sinsemilla.Positional.Export

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open PoseidonProof ParameterCheck RecoveryBlake2
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.Orchard (parameters)
open RecoveryJoinSplit.PallasGroup
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters
set_option maxRecDepth 8192

def startPoint (dom : Fin 2) (d : Fin 1024) : Point :=
  let n := if dom.val=0 then 51 else 109
  let q := if dom.val=0 then parameters.qIvk else parameters.qNote
  (double^[n] q).add (entryPoint (n-1) d)

/-- The proof is indexed by the selected group in the compiled circuit. -/
structure TableProof (C : ChipCircuit) (point : Fin 1024 → Point) where
  member : GroupMember C
  pin : Nat
  read : ∀ {w digit}, member.group.body.LocalHolds w → w 0=true →
    PositionalLookup.Inputs w digit → PointAt w pin (point digit)
  fill : ∀ w : Nat → Bool, w 0 = true → ∃ v, Reduction.Agree 11 w v ∧ member.group.body.LocalHolds v

def position? (C : ChipCircuit) (defs : Array ChipDef) (params : Parameters)
    (checked : ParameterCheck.check params 8 true) (j : Fin 109) :
    Option (TableProof C (entryPoint j.val)) := do
  let name := Positional.tableName j.val
  let m ← groupByName C name
  let d ← defs.find? (fun d => d.body.name == name)
  match row : params.positions[j.val]? with
  | none => none
  | some table =>
    if ok : SplitLookup.check {d with body := m.group.body} table then
      return ⟨m,1155,by
        intro w digit sat unit inp k
        have e := powerEntry parameters j.val 109 j.isLt digit
        have lookup : params.positions[j.val]?.bind (·[digit.val]?) =
            some (pointWord (entryPoint j.val digit)) := by
          rw [(check_iff ..).mp checked]
          change ((powers parameters 109).map (·.map pointWord))[j.val]?.bind (·[digit.val]?) = _
          rw [Array.getElem?_map]
          cases h : (powers parameters 109)[j.val]? with
          | none => simp [h] at e
          | some ps =>
            rw [h,Option.bind_some] at e
            simp only [Option.map_some,Option.bind_some,Array.getElem?_map,e,entryPoint]
        rw [row,Option.bind_some] at lookup
        have bit := SplitLookup.sound ok sat unit inp k
        rw [lookup,Option.getD_some] at bit
        exact bit.trans (pointWordBit _ _),by
        intro w _
        obtain ⟨v,h,e⟩ := SplitLookup.complete ok w
        exact ⟨v,h,e _ (fun _ _ => rfl)⟩⟩
    else none

def initial? (C : ChipCircuit) (defs : Array ChipDef) (params : Parameters)
    (ok : ParameterCheck.check params 8 true) (dom : Fin 2) :
    Option (TableProof C (startPoint dom)) := do
  let m ← groupByName C Positional.startNames[dom.val]!
  let d ← defs.find? (fun d => d.body.name == Positional.startNames[dom.val]!)
  match h : params.starts[dom.val]? with
  | none => none
  | some table =>
    if cert : PositionalLookup.check {d with body := m.group.body} table then
      return ⟨m,2055,by
        intro w digit sat unit inp k
        have e := checkedStart ok dom digit
        dsimp only at e
        rw [h,Option.bind_some] at e
        have bit := PositionalLookup.sound cert sat unit inp k.val k.isLt
        rw [e,Option.getD_some] at bit
        exact bit.trans (pointWordBit _ _),by
        intro w unit
        refine ⟨_,?_,PositionalLookup.complete cert unit (PositionalLookup.readInputs w)⟩
        intro i hi
        simp [PositionalLookup.witness,show i ≤ 10 by omega]⟩
    else none

structure Tables (C : ChipCircuit) where
  positions : ∀ j : Fin 109, TableProof C (entryPoint j.val)
  starts : ∀ j : Fin 2, TableProof C (startPoint j)

def tables? (C : ChipCircuit) (defs : Array ChipDef) (params : Parameters)
    (ok : ParameterCheck.check params 8 true) : Option (Tables C) := do
  return ⟨← CompiledWitness.collectFin? (position? C defs params ok),
    ← CompiledWitness.collectFin? (initial? C defs params ok)⟩

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
