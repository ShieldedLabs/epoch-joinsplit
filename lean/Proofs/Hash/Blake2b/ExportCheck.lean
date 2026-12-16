import Proofs.Hash.Blake2b.Records
import Circuit.Compile

/-! Identify each key and note PRF, then match the Lean certificate to the
emitted circuit's active packed copy equations. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2.ExportCheck

private def producer (d : ChipDef) (offset : Nat) : Option Nat := do
  let #[p] ← d.output[offset]? | none
  guard ((List.range 255).all (fun k => d.output[offset+k]? == some #[p+k]))
  return p

def calls (C : ChipCircuit) (defs : Array ChipDef) (chip : ChipDef) (hash : ChipGroup) :
    Option (Array (Calls × Reducer)) := do
  let group := fun (name : String) => C.groups.find? (fun g => g.body.name == name)
  let keys ← group "jsKeys"
  let notes ← group "jsNote"
  let base ← group "jsToBase"
  let scalar ← group "jsToScalar"
  let keyDef ← defs.find? (fun d => d.body.name == "jsKeys")
  let noteDef ← defs.find? (fun d => d.body.name == "jsNote")
  let ak ← producer keyDef 0
  let nk ← producer keyDef 255
  let psi ← producer noteDef 510
  let keyScalar := keyDef.calls.filter (fun c => c.callee == "jsToScalar")
  let keyBase := keyDef.calls.filter (fun c => c.callee == "jsToBase")
  let noteBase := noteDef.calls.filter (fun c => c.callee == "jsToBase")
  let noteScalar := noteDef.calls.filter (fun c => c.callee == "jsToScalar")
  let keyHash := keyDef.calls.filter (fun c => c.callee == "blake2bCompress")
  let noteHash := noteDef.calls.filter (fun c => c.callee == "blake2bCompress")
  guard (keys.invocations == 1 && notes.invocations == 4 && base.invocations == 5 && scalar.invocations == 7 &&
    keyBase.size == 1 && noteBase.size == 1 && noteScalar.size == 1 && keyScalar.size == 3 && keyHash.size == 4 && noteHash.size == 3)
  let external := keyScalar[1]!.retPin
  let mut sites := #[]
  for j in List.finRange 4 do
    let c : Calls := ⟨chip,hash,j.val,keyRecord keys ak nk external j⟩
    let useBase := j.val == 1
    let idx := if useBase then 0 else if j.val == 0 then 0 else j.val-1
    let r : Reducer := ⟨keys,0,keyHash[j.val]!.retPin,if useBase then base else scalar,idx,
      (if useBase then keyBase[0]! else keyScalar[idx]!).retPin⟩
    sites := sites.push (c,r)
  for j in [:4] do
    for randomness in [false,true] do
      let first := 4+3*j+randomness.toNat
      let c : Calls := ⟨chip,hash,first,noteRecord notes j psi randomness⟩
      let r : Reducer := ⟨notes,j,noteHash[if randomness then 2 else 0]!.retPin,
        if randomness then scalar else base,if randomness then 3+j else 1+j, (if randomness then noteScalar[0]! else noteBase[0]!).retPin⟩
      sites := sites.push (c,r)
  return sites

end Ironwood.R1CS.Circuit.RecoveryBlake2.ExportCheck
