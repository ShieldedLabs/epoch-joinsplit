import Spec.Recovery.Blake2b
import Spec.Blake3
import Init.Data.Nat.PowMod
import Batteries.Data.List.Basic

/-! Mathematical primitives for the spending-key branch of the Recovery
JoinSplit. The only parameters are public protocol constants. The description
uses affine coordinates, complete addition and the ordinary Poseidon matrix.
It imports no circuit code, witness hints or optimized arithmetic schedules. -/
namespace RecoveryJoinSplit
open HashBased

def baseModulus : Nat := 2^254 + 45560315531419706090280762371685220353
def scalarModulus : Nat := 2^254 + 45560315531506369815346746415080538113
abbrev Base := Fin baseModulus
abbrev Scalar := Fin scalarModulus

private def field (n : Nat) : Base := ⟨n % baseModulus, Nat.mod_lt _ (by decide)⟩
def scalar (n : Nat) : Scalar := ⟨n % scalarModulus, Nat.mod_lt _ (by decide)⟩

inductive Point where
  | identity
  | affine (x y : Base)
  deriving DecidableEq, Inhabited

def Point.onCurve : Point → Prop
  | .identity => True
  | .affine x y => y*y = x*x*x + field 5

def Point.extract : Point → Base
  | .identity => field 0
  | .affine x _ => x

/-- Canonical Pallas encoding. Bit 255 selects the parity of y. -/
def Point.encode : Point → Bytes 32
  | .identity => le 32 0
  | .affine x y => le 32 (x.val + 2^255 * (y.val%2))

private def inverse (x : Base) : Base := field (Nat.powMod x.val (baseModulus-2) baseModulus)

/-- Complete Pallas addition in affine coordinates. -/
def Point.add : Point → Point → Point
  | .identity, q => q
  | p, .identity => p
  | .affine x y, .affine u v =>
    if x = u && y + v = field 0 then .identity else
    let slope := if x = u then field 3*x*x*inverse (field 2*y) else (v-y)*inverse (u-x)
    let xx := slope*slope-x-u
    .affine xx (slope*(x-xx)-y)

def Point.scale (p : Point) (s : Scalar) : Point :=
  ((List.range 255).foldl (fun (v : Point × Point) i =>
    (if s.val.testBit i then v.1.add v.2 else v.1, v.2.add v.2)) (.identity,p)).1

/-- Standard Orchard public constants, before any fixed-base window expansion
or change of basis for the optimized Poseidon permutation. -/
structure Parameters where
  spendGenerator : Point
  nullifierGenerator : Point
  ivkBlinder : Point
  noteBlinder : Point
  qIvk : Point
  qNote : Point
  sinsemilla : Fin 1024 → Point
  roundConstant : Fin 64 → Fin 3 → Base
  mds : Fin 3 → Fin 3 → Base

def bits (n width : Nat) : List Bool := (List.range width).map n.testBit

def littleNat (v : Array UInt8) : Nat :=
  v.foldr (fun b acc => b.toNat + 256*acc) 0

def chunkDigit (l : List Bool) : Fin 1024 :=
  Fin.ofNat 1024 (l.foldr (fun b n => b.toNat+2*n) 0)

/-- Each 10-bit little-endian digit updates the accumulator by (a + S[d]) + a.
A short final digit is zero-extended. All additions include exceptional cases. -/
def sinsemillaHash (p : Parameters) (initial : Point) (message : List Bool) : Point :=
  (message.toChunks 10).foldl (fun a chunk => (a.add (p.sinsemilla (chunkDigit chunk))).add a) initial

def poseidon (p : Parameters) (x y : Base) : Base :=
  let initial : Vector Base 3 := #v[x, y, field (2^65)]
  let final := (List.finRange 64).foldl (fun (s : Vector Base 3) i =>
    let afterSBox := Vector.ofFn fun j : Fin 3 =>
      let t := s.get j + p.roundConstant i j
      if i.val < 4 || i.val ≥ 60 || j.val = 0 then t*t*t*t*t else t
    Vector.ofFn fun j => (p.mds j 0)*(afterSBox.get 0) +
      (p.mds j 1)*(afterSBox.get 1) + (p.mds j 2)*(afterSBox.get 2)) initial
  final.get 0

def expandSeed (seed : Bytes 32) (tag : UInt8) (data : Array UInt8 := #[]) : Nat :=
  let personal : Bytes 16 := ⟨"Zcash_ExpandSeed".toUTF8.data, by decide⟩
  littleNat (Blake2b.hash personal (seed.toArray ++ #[tag] ++ data)).toArray

def deriveKey (context : String) (data : Array UInt8) : Digest :=
  let key := BLAKE3.hashValue BLAKE3.iv 32 context.toUTF8.data
  BLAKE3.hashValue (Vector.ofFn fun i => BLAKE3.readWord key.toArray (4*i.val)) 64 data

def leafHash (cmx rho : Base) : Digest :=
  deriveKey "Zcash Ironwood recovery leaf v1" ((le 32 cmx.val ++ le 32 rho.val).toArray)

def parentHash (level : Nat) (left right : Digest) : Digest :=
  deriveKey s!"Zcash Ironwood recovery interior node v1, level {level}" (left ++ right).toArray

def membershipRoot (cmx rho : Base) (pos : BitVec 32) (siblings : Fin 32 → Digest) : Digest :=
  (List.finRange 32).foldl (fun node i => if pos.getLsbD i.val then parentHash i.val (siblings i) node
    else parentHash i.val node (siblings i)) (leafHash cmx rho)

/-- Canonical reductions of 512-bit PRF outputs. -/
def baseFromNat := field

end RecoveryJoinSplit
