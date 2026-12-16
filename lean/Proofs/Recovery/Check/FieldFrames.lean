import Circuit.Compile
import Proofs.Arithmetic.Residues.Witness.Wide
import Proofs.Arithmetic.Residues.Witness.Negacyclic
import Proofs.Hash.Poseidon.BatchFrameWitness
import Proofs.Hash.Poseidon.Round.Writer
import Proofs.Hash.Poseidon.FieldWitness

/-! Check all four residue programs once. Return both the arithmetic
contracts consumed by extraction and the local witness constructors. -/
open Ironwood.R1CS Ironwood.R1CS.Circuit Ironwood.R1CS.Circuit.JoinSplit

namespace RecoveryLayout

structure FieldFrames (C : ChipCircuit) where
  mul : PointFrame.CertifiedArithmetic C .mul
  square : PointFrame.CertifiedArithmetic C .square
  matrix : PoseidonProof.Registered C
  fused : PoseidonProof.FusedMember C
  mulWriter : PointFrame.ProductGroup C false
  squareWriter : PointFrame.ProductGroup C true
  matrixWriter : PoseidonProof.MatrixWriter C
  fusedWriter : PoseidonProof.FusedWriter C

def fieldFrames (l : CircuitLayout) (permutation : PoseidonProof.Schedule) :
    IO (FieldFrames l.circuit) := do
  let C := l.circuit
  let mut matrixFamily : Option (PoseidonProof.Registered C) := none
  let mut fusedFamily : Option (PoseidonProof.FusedMember C) := none
  let mut honestMds : Option (PoseidonProof.MatrixWriter C) := none
  let mut honestFused : Option (PoseidonProof.FusedWriter C) := none
  let mut mulCert : Option (PointFrame.CertifiedArithmetic C .mul) := none
  let mut squareCert : Option (PointFrame.CertifiedArithmetic C .square) := none
  let mut honestMulGroup : Option (PointFrame.ProductGroup C false) := none
  let mut honestSqGroup : Option (PointFrame.ProductGroup C true) := none
  let targets := #[("pallasMul",0,1021,#[766]),("pallasSquare",0,766,#[511])]
  let targets := targets ++ #[("pallasMds",0,2302,#[766,1021,1276]),
    ("jsPoseidonPartial",2304,6391,#[4090,4600,4855,5110,5365])]
  for (name,e,fresh,starts) in targets do
    let some groupMember := PoseidonProof.groupByName C name | throw (IO.userError s!"missing residue frame {name}")
    let group := groupMember.group
    for j in [:starts.size] do
      unless ResidueCanonical.check group.body (e+254*j) starts[j]! (fresh+125*j) do
        throw (IO.userError s!"incorrect canonical field result in {name}, index {j}")

    let count := match name with
      | "pallasMul" => 40 | "pallasSquare" => 30 | "pallasMds" => 90 | _ => 130
    let some d := l.defs.find? (fun d => d.body.name == name)
      | throw (IO.userError s!"missing residue definition {name}")
    let some splits := ResidueSplit.locate {d with body := group.body}
      | throw (IO.userError s!"incorrect cyclic residue split in {name}")
    unless splits.size == count do
      throw (IO.userError s!"expected {count} cyclic splits in {name}, found {splits.size}")
    for leaf in splits do
      unless ResidueIdentity.negaSplit group.body (leaf.e+leaf.width) leaf.input
          (leaf.result+leaf.width) leaf.width do
        throw (IO.userError s!"incorrect negacyclic split in {name} at gate {leaf.e}")
      unless (ResidueIdentity.negaSplitConstruction group.body (leaf.e+leaf.width) leaf.input
          (leaf.result+leaf.width) leaf.width).isSome && leaf.width>0 &&
          leaf.input+2*leaf.width≤leaf.result+leaf.width do
        throw (IO.userError s!"no validated negacyclic split witness in {name} at gate {leaf.e+leaf.width}")
    IO.println s!"Checked honest negacyclic residue witnesses for {splits.size} splits in {name}."
    let some wide := ResidueFold.locateWide {d with body := group.body}
      | throw (IO.userError s!"incorrect wide Mersenne reduction in {name}")
    unless wide.size == count do
      throw (IO.userError s!"expected {count} wide reductions in {name}, found {wide.size}")
    for fold in wide do
      unless (fold.construction group.body).isSome do
        throw (IO.userError s!"no validated wide-reduction witness schedule in {name} at gate {fold.gate}")
    IO.println s!"Checked honest witness construction for {wide.size} wide Mersenne reductions in {name}."
    let schedules ← match ResidueIdentity.fieldSchedules {d with body := group.body} wide splits e fresh with
      | .error msg => throw (IO.userError s!"{name}: {msg}")
      | .ok schedules => pure schedules
    for (fieldOp,sched) in schedules do
      let k := sched.low + ResidueIdentity.doubled .trunc fieldOp
      let localOp := fieldOp.translate fun x => {x with bits := k}
      unless (localOp.construction .trunc group.body k sched.lowAddress.1 sched.lowAddress.2).isSome do
        throw (IO.userError s!"no validated low field witness in {name} at gate {sched.lowAddress.1}")
      for j in ResidueIdentity.widths do
        for neg in [false,true] do
          let addr := sched.branch j neg
          let localOp := fieldOp.translate fun x => ((sched.tree j x).getD default).span neg
          let mode := if neg then PastaResidues.Wrap.nega else PastaResidues.Wrap.cyclic
          unless (localOp.construction mode group.body j addr.1 addr.2).isSome do
            throw (IO.userError s!"no validated field witness in {name} at gate {addr.1}, width {j}, negative={neg}")
    IO.println s!"Checked honest witness construction for {schedules.size * (1+2*ResidueIdentity.widths.length)} low, cyclic and negacyclic arithmetic leaves in {name}."
    if name == "pallasMul" || name == "pallasSquare" then
      let some (_,s) := schedules[0]? | throw (IO.userError s!"missing field schedule in {name}")
      let frame := {d with body := group.body}
      if name == "pallasMul" then
        let some writer := ResidueIdentity.productWriter frame false s
          | throw (IO.userError "missing packed residue multiplication witness constructor")
        honestMulGroup := some ⟨groupMember,frame,rfl,writer⟩
      else
        let some writer := ResidueIdentity.productWriter frame true s
          | throw (IO.userError "missing packed residue squaring witness constructor")
        honestSqGroup := some ⟨groupMember,frame,rfl,writer⟩
      IO.println s!"Certified honest witnesses for all {group.body.packets*64} packed gates and the declared return of {name}."
    if name != "jsPoseidonPartial" then
      let kind : PoseidonProof.Arithmetic := match name with
        | "pallasMul" => .mul | "pallasSquare" => .square | _ => .matrix (permutation.round 0).mix
      let some (_,fallback) := schedules[0]? | throw (IO.userError "missing arithmetic certificate")
      let plans := fun j => (schedules[j]?.map Prod.snd).getD fallback
      unless kind.usesReturns d do throw (IO.userError s!"incorrect {name} return pins")
      match name with
      | "pallasMul" => mulCert := PointFrame.certifyArithmetic C .mul name plans
      | "pallasSquare" => squareCert := PointFrame.certifyArithmetic C .square name plans
      | _ =>
        let m := (permutation.round 0).mix
        let some batch := ResidueIdentity.batchRegion group.body 0 766 2302 PoseidonProof.matrixArgs schedules
          | throw (IO.userError "incomplete tuned MDS arithmetic witness")
        if ck : (PoseidonProof.Arithmetic.matrix m).certified group.body plans ∧ (PoseidonProof.Arithmetic.matrix m).usesReturns d then
          honestMds := some (PoseidonProof.matrixWriter groupMember d plans batch ck.1 ck.2)
        else throw (IO.userError "incorrect tuned MDS witness output or field operation")
        matrixFamily := PoseidonProof.register C kind name plans
        unless matrixFamily.isSome do throw (IO.userError s!"invalid {name} field contract")
    if name == "jsPoseidonPartial" then
      let some fused := PoseidonProof.Fused.fromFields (permutation.round 4).mix schedules
        | throw (IO.userError "missing fused Poseidon field operations")
      let some region := ResidueIdentity.batchRegion group.body 2304 3835 6391 PoseidonProof.partialArgs schedules
        | throw (IO.userError "incorrect complete fused partial-round residue schedule")
      if accepted : fused.check group.body ∧ PoseidonProof.fusedReturns d ∧
          PoseidonProof.roundBounds {d with body:=group.body} false then
        fusedFamily := some ⟨groupMember,fused,accepted.1⟩
        honestFused := some ⟨groupMember,d,fused,region,accepted.1,accepted.2.1,accepted.2.2⟩
      else throw (IO.userError "fused Poseidon round differs from its permutation matrix or physical pin bounds")
    IO.println s!"Certified {schedules.size} full-width field output(s) in {name}."
  IO.println "Checked all wide Mersenne reductions and both two-limb residue splits in the field arithmetic frames."
  let some mul := mulCert | throw (IO.userError "missing certified Pallas multiplication")
  let some sqr := squareCert | throw (IO.userError "missing certified Pallas square")
  let some matrix := matrixFamily | throw (IO.userError "missing certified MDS map")
  let some fused := fusedFamily | throw (IO.userError "missing certified partial round")
  let some mw := honestMulGroup | throw (IO.userError "missing multiplication writer")
  let some sw := honestSqGroup | throw (IO.userError "missing square writer")
  let some md := honestMds | throw (IO.userError "missing MDS writer")
  let some fw := honestFused | throw (IO.userError "missing partial round writer")
  return ⟨mul, sqr, matrix, fused, mw, sw, md, fw⟩

end RecoveryLayout
