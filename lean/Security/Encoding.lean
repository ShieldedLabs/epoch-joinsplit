import Security.Experiment
import Spec.RecoveryJoinSplit

/-! Canonical encodings used by the verifier bridge and the input and
output size lemmas. The mathematical extractor consumes typed values. -/
namespace Ironwood.Security
open RecoveryJoinSplit

abbrev Bytes := List UInt8

def le (width n : ℕ) := (HashBased.le width n).toList
def setupBytes (u : Setup) := (List.ofFn u).flatMap fun w => le 8 w.val
def digestBytes (d : Digest) := le 16 d.1.toNat ++ le 16 d.2.toNat
def historyBytes (h : History) : Bytes :=
  h.flatMap fun ((cv, (a,b), n, len, flags), x, y) =>
    digestBytes cv ++ digestBytes a ++ digestBytes b ++ le 8 n.toNat ++
    le 4 len.toNat ++ le 4 flags.toNat ++ digestBytes x ++ digestBytes y

-- Include full affine coordinates, even for private points.
def pointBytes : Point → Bytes
  | .identity => [0]
  | .affine x y => 1 :: (le 32 x.val ++ le 32 y.val)

def openingBytes (o : Opening) :=
  pointBytes o.gd ++ o.seed.toList ++ le 8 o.value.toNat

def witnessBytes (t : Transfer) : Bytes :=
  t.spendingKey.toList ++ (List.ofFn t.inputs).flatMap (fun i =>
    openingBytes i.toOpening ++ [i.internal.toUInt8] ++ le 32 i.rho.val ++
    le 4 i.position.toNat ++ (List.ofFn i.siblings).flatMap Vector.toList) ++
    (List.ofFn t.outputs).flatMap (fun o => openingBytes o.toOpening ++ pointBytes o.pk)

end Ironwood.Security
