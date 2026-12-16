namespace HashBased

abbrev Bytes (n : Nat) := Vector UInt8 n
abbrev Digest := Bytes 32
abbrev Node := Bytes 16

structure Blake3 where
  hash : ByteArray → Digest
  keyed : {n : Nat} → Digest → Bytes n → Digest

def le (n x : Nat) : Bytes n := Vector.ofFn fun i => (x >>> (8 * i.val)).toUInt8

/-- At height z, hash the ordered children at their parent's index. Siblings start at the leaf. -/
def pathRoot (parent : Nat → Nat → Bytes (n + n) → Bytes n)
    (leaf : Bytes n) (index : Nat) (siblings : Fin height → Bytes n) : Bytes n :=
  (List.finRange height).foldl (fun node z =>
    let children := if index.testBit z.val then siblings z ++ node else node ++ siblings z
    parent z.val (index >>> (z.val + 1)) children) leaf

end HashBased
