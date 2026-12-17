import Boundary.Placement

/-! Cross-check the production allocator on the pinned kernel. This
tests one export. It does not certify the Rust loader or allocator. -/
open Ironwood.Boundary.Placement Ironwood.Composition

def main (args : List String) : IO Unit := do
  let [name,path] := args | throw <| IO.userError "expected profile and placement file"
  let profile : Ironwood.Privacy.Mask.Profile ← match name with
    | "standard" => pure .standard
    | "tight" => pure .tight
    | _ => throw <| IO.userError "unknown mask profile"
  let valid := check profile
  let a ← readTable (← IO.FS.readBinFile path)
  unless valid a do throw <| IO.userError "invalid Recovery placement"
  unless a.count N = N - 981904 do throw <| IO.userError "unexpected private pair count"
  let some i := a.findIdx? (· != N) | throw <| IO.userError "no private pair"
  if valid ((a.set! 0 a[i]!).set! i N) then throw <| IO.userError "mapped a public pair"
  for (name,j) in [("duplicate",a[N+1]!), ("missing pad",N),
      ("reserved prefix",16383), ("mask",16384), ("out of range",N+1)] do
    if valid (a.set! N j) then throw <| IO.userError s!"accepted {name}"
  IO.println s!"Checked {name} placement, 981904 private pairs, 114 pads and 3 helpers against the Lean mask schedule."
