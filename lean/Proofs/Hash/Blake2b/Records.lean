import Proofs.Hash.Blake2b.Prf

/-! The six ExpandSeed uses in the independent Recovery statement, expressed
in the caller's physical message pins. Scalar and base-field encodings pad a
255-bit value to 32 bytes. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2

def fieldSource (g : ChipGroup) (i start k : Nat) : Refs :=
  if k < 255 then wire g i (start+k) else []

/-- Three seed-only invocations derive the spend scalar, nk and external
randomness. The internal derivation seeds with the external randomness and
uses the encoded ak and nk as its 64 auxiliary bytes. -/
def keyRecord (keys : ChipGroup) (ak nk ext : Nat) (j : Fin 4) : Record :=
  if j.val < 3 then ⟨fun k => wire keys 0 (1+k), UInt8.ofNat (6+j.val), 0,fun _ => []⟩
  else ⟨fieldSource keys 0 ext,0x83,64,fun k =>
    if k < 256 then fieldSource keys 0 ak k else fieldSource keys 0 nk (k-256)⟩

/-- The note frame's first 576 input bits encode gd, pk and value. Its next
255 encode rho, followed by 256 seed bits. The randomness PRF appends the
canonical encoding of the returned psi field element. -/
def noteRecord (note : ChipGroup) (i psi : Nat) (randomness : Bool) : Record :=
  let seed := fun k => wire note i (832+k)
  if randomness then ⟨seed,0x0b,136,fun k =>
    if k < 576 then wire note i (1+k) else if k < 832 then fieldSource note i 577 (k-576)
    else fieldSource note i psi (k-832)⟩
  else ⟨seed,0x09,32,fieldSource note i 577⟩

/-- Candidate copy equations for a single compression, in its input ABI order. -/
def Calls.requests (c : Calls) (b : Nat) (last : Bool) : Array Refs := Id.run do
  let fetch := fun (first k : Nat) (f : Nat → Refs) => busRefs c.group (c.first+b) first f k
  let mut result := #[]
  for k in [:512] do result := result.push (fetch 0 k (c.cvSource b))
  for k in [:1024] do result := result.push (fetch 8 k (fun j => c.record.src (1024*b+j)))
  for k in [:64] do result := result.push (fetch 24 k (fun j => constant ((BitVec.ofNat 64 (c.count b)).getLsbD j)))
  for k in [:64] do result := result.push (fetch 25 k (fun j => constant ((flags last).getLsbD j)))
  return result

def Reducer.requests (r : Reducer) (c : Calls) : Array Refs := Id.run do
  let mut result := #[]
  for k in List.finRange 512 do
    result := result.push (equation (r.caller.pinRef r.callerIndex (r.retPin+k.val))
      (returned c.chip c.group (c.first+c.lastIndex) k))
    result := result.push (equation (r.group.pinRef r.invocation (1+k.val))
      (wire r.caller r.callerIndex (r.retPin+k.val)))
  return result

end Ironwood.R1CS.Circuit.RecoveryBlake2
