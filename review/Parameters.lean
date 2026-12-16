import Spec.Recovery.Orchard

/-! Compare the values used by the relation directly with the locked
parameter generator. This runs without the circuit or protocol proofs. -/
open RecoveryJoinSplit Orchard

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the generated eight-bit window table")
  let table ← IO.FS.readBinFile file
  let field (i : Nat) (x : Base) : IO Unit := do
    unless table.extract (32*i) (32*(i+1)) == ⟨(HashBased.le 32 x.val).toArray⟩ do
      throw (IO.userError s!"field mismatch at record {i}")
  let point (i : Nat) (p : Point) : IO Unit := do
    let .affine x y := p | throw (IO.userError s!"identity at record {i}")
    field i x
    field (i+1) y
  for i in List.finRange 1024 do point (2*i.val) (parameters.sinsemilla i)
  point 2048 parameters.qIvk
  point 2050 parameters.qNote
  -- Each scalar window entry is (x,y,x²). Digit one in the first window
  -- is the base. There are 31 eight-bit windows and one seven-bit window.
  let stride := 3 * (31 * 256 + 128)
  let bases := [parameters.spendGenerator,parameters.ivkBlinder,
    parameters.noteBlinder,parameters.nullifierGenerator]
  for p in bases, i in [0:4] do point (2052 + i*stride + 3) p
  let rounds := 2052 + 4*stride
  for i in List.finRange 64 do
    for j in List.finRange 3 do field (rounds + 3*i.val + j.val) (parameters.roundConstant i j)
  for i in List.finRange 3 do
    for j in List.finRange 3 do field (rounds + 192 + 3*i.val + j.val) (parameters.mds i j)
  unless table.size == 32*(rounds + 192 + 9) do throw (IO.userError "wrong parameter file size")
  IO.println "Matched 1,030 Orchard points and 201 Poseidon field elements."
