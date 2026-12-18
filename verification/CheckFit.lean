import Boundary.Fit
import Circuit.Recovery

/-! Run the placement step of Review.Protocol.Recovery.loadSession on the actual compiled
circuit, independently of Rust and the proof of the security games. -/
open Ironwood.Boundary.Placement Ironwood.R1CS.Circuit.JoinSplit

def main : IO Unit := do
  let l ← compiledRecovery
  let some ⟨p,_⟩ := fit? l.circuit
    | throw (IO.userError "no checked covering placement")
  let used := pairs - p.data.count pairs
  IO.println s!"Checked placement of {used} private pairs, 114 pads and 3 helpers."
