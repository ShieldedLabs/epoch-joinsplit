import Proofs.Arithmetic.Residues.Field

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PastaResidues

private def lowWidth (row : Leaf) := if row.linear.isEmpty then pairConfig.low else linearConfig.low

private structure Position where
  output : Nat
  width : Nat -- zero identifies the low power-of-two leaf
  negative : Bool
  address : Address
  deriving Inhabited

private def positions (chip : ChipDef) (rows : Array Leaf) (trees : Nat → Span → Option Tree)
    (firstGate firstPin : Nat) : Except String (Array Position) := do
  let mut out := #[]
  let mut st := (firstGate,firstPin)
  for row in rows do
    let k := lowWidth row + doubled .trunc row
    let small := row.translate (fun x => {x with bits := k})
    out := out.push ⟨row.remainder.pin,0,false,st⟩
    let some s := small.candidate .trunc k st.1 st.2 | throw "missing low leaf"
    st := (s.gate,s.pin)
  for j in widths do
    let batches := if chip.body.name == "pallasMds" then rows.map (fun row => #[row]) else #[rows]
    for batch in batches do
      let some last := trees j batch.back!.remainder | throw "missing final residue split"
      let some start := last.after | throw "missing arithmetic after split"
      st := start
      for neg in [true,false] do
        for row in batch do
          let some small := row.mapSpans (fun x => (trees j x).map (·.span neg))
            | throw "missing operand residue"
          out := out.push ⟨row.remainder.pin,j,neg,st⟩
          let some s := small.candidate (if neg then .nega else .cyclic) j st.1 st.2
            | throw "missing odd-modulus leaf"
          st := (s.gate,s.pin)
  return out

/-- Reconstruct the independently checked residue schedule for a consecutive
batch. Embedded squares may be separated by other arithmetic in the frame. -/
def schedulesFor (chip : ChipDef) (rows : Array Leaf) (wide : Array ResidueFold.Site) (splits : Array ResidueSplit.Site)
    (canonicalGate canonicalFresh : Nat) : Except String (Array (Leaf × Schedule)) := do
  let count := rows.size
  let trees := findTree wide splits
  let places ← positions chip rows trees (canonicalGate+254*count) (canonicalFresh+125*count)
  return rows.mapIdx fun i row =>
    let address := fun k neg => ((places.find? (fun p =>
      p.output == row.remainder.pin && p.width == k && p.negative == neg)).getD default).address
    (row,⟨lowWidth row,address 0 false,address,trees,canonicalGate+254*i,canonicalFresh+125*i⟩)

/-- A candidate schedule carries gate and pin addresses only. The checked
contract for every returned schedule is `field_sound`. -/
def fieldSchedules (chip : ChipDef) (wide : Array ResidueFold.Site) (splits : Array ResidueSplit.Site)
    (canonicalGate canonicalFresh : Nat) : Except String (Array (Leaf × Schedule)) := do
  let some rows := sourceRows chip | throw "missing field arguments"
  let name := chip.body.name
  let count := if name == "jsPoseidonPartial" then 5 else if name == "pallasMds" then 3 else 1
  unless count == rows.size do throw s!"expected {count} field outputs, got {rows.size}"
  schedulesFor chip rows wide splits canonicalGate canonicalFresh

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
