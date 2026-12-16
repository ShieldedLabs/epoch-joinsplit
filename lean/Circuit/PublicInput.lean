import Model
import Spec.Bytes

/-! The public input to the Recovery R1CS. The first word supplies the
constant one. The following words carry exactly the bytes of Statement.encode. -/
namespace Ironwood.R1CS
open HashBased

def readLe64 (pub : ByteArray) (offset : Nat) : Word :=
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i =>
    acc ||| ((pub[offset + i]?.getD 0).toNat <<< (8 * i))) 0

namespace Circuit.JoinSplit.Public

/-- One affine unit followed by the 25 little-endian statement words. -/
def pack (bytes : Bytes 200) : Witness 26 := fun i =>
  if i.val = 0 then 1 else readLe64 ⟨bytes.toArray⟩ (8*(i.val-1))

/-- Adapt the fixed public ABI to the public-prefix size certified for an export. -/
def packFor {n : Nat} (size : n = 26) (bytes : Bytes 200) : Witness n :=
  fun i => pack bytes ⟨i.val, size ▸ i.isLt⟩

end Circuit.JoinSplit.Public
end Ironwood.R1CS
