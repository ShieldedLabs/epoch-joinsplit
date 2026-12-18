import Spec.Recovery.Primitives

/-!
# Recovery JoinSplit

`Statement` is public and `Transfer` is private. Read `Statement.encode` for the
byte order and `opens` for the full spending-key relation. It combines the
transaction rules with the domain of all five sequential Sinsemilla hashes.
The model is independent of the circuit builder and proof system.

## Sources and scope

This is our Lean formalization of a proposed transfer. The circuit proofs
establish agreement with `opens`. Reviewers must compare this relation with
the sources below. Consensus adoption and equivalence to upstream Rust
are outside the scope of these proofs.

* The [PQZcash cost model](https://github.com/zcash/pqzcash/blob/a838768cff970964b0154b5191ad771b3d198c82/ragu-pcs/statement-ironwood-joinsplit.md)
  gives the public and private inputs, the two-input, two-output transfer
  rules and the signed balance. It leaves some protocol choices open.
* [ZIP 2005](https://zips.z.cash/zip-2005) defines or references the key and
  note derivations. This model covers the spending-key branch only.
* [Orchard recovery](https://github.com/zcash/orchard/blob/c7d0bf3c6ca88fd1e1c82b2c8fa4043c13389bcc/src/circuit/recovery.rs)
  supplies the concrete recoverable note derivation and the 32-level
  BLAKE3 rehash tree.
* `Sequential.defined` follows the [Orchard recovery checks](https://github.com/zcash/orchard/blob/b1914ed266ba738fe560aa1ad8272015daef4d0f/src/circuit/recovery.rs#L39-L54)
  and [Halo 2 gadget](https://github.com/zcash/halo2/blob/687299c0d0002c7cc9521eb68eef061ad8ff9f05/halo2_gadgets/src/ecc/chip/complete_curve.rs#L233-L395).
  Each Sinsemilla step checks distinct x-coordinates twice. The final
  addition of commitment randomness uses complete addition.

`Spec.Recovery.Orchard` records the sources of the parameter tables.
SigHash is part of the public encoding and is bound by the enclosing proof transcript.
-/
namespace RecoveryJoinSplit
open HashBased

structure Keys where
  authorizationPoint : Point
  nk : Base
  externalIvk : Base
  internalIvk : Base

def keys (p : Parameters) (sk : Bytes 32) : Keys :=
  let ak := p.spendGenerator.scale (scalar (expandSeed sk 0x06))
  let nk := baseFromNat (expandSeed sk 0x07)
  let ext := scalar (expandSeed sk 0x08)
  let int := scalar (expandSeed (le 32 ext.val) 0x83
    ((le 32 ak.extract.val ++ le 32 nk.val).toArray))
  let h := sinsemillaHash p p.qIvk (bits ak.extract.val 255 ++ bits nk.val 255)
  let ivk := fun r => (h.add (p.ivkBlinder.scale r)).extract
  ⟨ak,nk,ivk ext,ivk int⟩

structure Opening where
  gd : Point
  seed : Bytes 32
  value : BitVec 64

structure InputNote extends Opening where
  internal : Bool
  rho : Base

structure Input extends InputNote where
  position : BitVec 32
  siblings : Fin 32 → Digest

structure Output extends Opening where
  pk : Point

structure Transfer where
  spendingKey : Bytes 32
  inputs : Fin 2 → Input
  outputs : Fin 2 → Output

structure Statement where
  anchor : Digest
  nullifier : Fin 2 → Base
  commitmentX : Fin 2 → Base
  net : BitVec 64
  sigHash : Digest

/-- Exact 200-byte public record, in the word order consumed by the kernel. -/
def Statement.encode (s : Statement) : Bytes 200 :=
  s.anchor ++ le 32 (s.nullifier 0).val ++ le 32 (s.nullifier 1).val ++
    le 32 (s.commitmentX 0).val ++ le 32 (s.commitmentX 1).val ++ le 8 s.net.toNat ++ s.sigHash

/-- Return the full note commitment and the field element psi needed in the
nullifier. The PRF hashes byte encodings. Sinsemilla sees 255-bit field elements. -/
def openNote (p : Parameters) (o : Opening) (pk : Point) (rho : Base) : Point × Base :=
  let fields := o.gd.encode ++ pk.encode ++ le 8 o.value.toNat
  let psi := baseFromNat (expandSeed o.seed 0x09 (le 32 rho.val).toArray)
  let rcm := scalar (expandSeed o.seed 0x0b ((fields ++ le 32 rho.val ++ le 32 psi.val).toArray))
  let msg := bits (littleNat fields.toArray) 576 ++ bits rho.val 255 ++ bits psi.val 255
  ((sinsemillaHash p p.qNote msg).add (p.noteBlinder.scale rcm), psi)

structure OpenedInput where
  cmx : Base
  nf : Base

def openInput (p : Parameters) (k : Keys) (i : InputNote) : OpenedInput :=
  let ivk := if i.internal then k.internalIvk else k.externalIvk
  let (cm,psi) := openNote p i.toOpening (i.gd.scale (scalar ivk.val)) i.rho
  let t := poseidon p k.nk i.rho + psi
  ⟨cm.extract, (cm.add (p.nullifierGenerator.scale (scalar t.val))).extract⟩

def outputCommitment (p : Parameters) (o : Output) (rho : Base) : Base :=
  (openNote p o.toOpening o.pk rho).1.extract

def Keys.valid (k : Keys) : Prop :=
  k.authorizationPoint ≠ .identity ∧ k.externalIvk.val ≠ 0 ∧ k.internalIvk.val ≠ 0

def Opening.valid (o : Opening) : Prop := o.gd.onCurve ∧ o.gd ≠ .identity

def Transfer.balanced (t : Transfer) (net : BitVec 64) : Prop :=
  ((t.inputs 0).value.toNat : Int) + (t.inputs 1).value.toNat =
    ((t.outputs 0).value.toNat : Int) + (t.outputs 1).value.toNat + net.toInt

/-- Transaction relation for a specific private opening. The zero-value exception
affects only membership. Both output rho values come from the corresponding
input nullifiers. Consensus checks nullifier freshness and anchor recognition. -/
def transferRules (p : Parameters) (s : Statement) (t : Transfer) : Prop :=
  let k := keys p t.spendingKey
  k.valid ∧ t.balanced s.net ∧ ∀ j : Fin 2,
    let input := t.inputs j
    let output := t.outputs j
    let opened := openInput p k input.toInputNote
    input.toOpening.valid ∧ output.toOpening.valid ∧ output.pk.onCurve ∧
    s.nullifier j = opened.nf ∧
    (input.value = 0 ∨ membershipRoot opened.cmx input.rho input.position input.siblings = s.anchor) ∧
    s.commitmentX j = outputCommitment p output opened.nf

/-! ## Sequential Sinsemilla

The note and key formulas above calculate values with total group addition.
Each hash must also be defined under the following sequential evaluation.
The final addition of commitment randomness uses complete addition.
-/
namespace Sequential

def distinctX : Point → Point → Bool
  | .affine x _, .affine y _ => x != y
  | _, _ => false

/-- Both incomplete additions of a sequential chunk must be defined. -/
def chain (p : Parameters) (a : Point) : List (List Bool) → Option Point
  | [] => some a
  | x::xs =>
    let b := p.sinsemilla (chunkDigit x)
    let u := a.add b
    if distinctX a b && distinctX u a then chain p (u.add a) xs else none

def hash (p : Parameters) (a : Point) (message : List Bool) :=
  chain p a (message.toChunks 10)

def noteBits (o : Opening) (pk : Point) (rho : Base) :=
  let fields := o.gd.encode ++ pk.encode ++ le 8 o.value.toNat
  let psi := baseFromNat (expandSeed o.seed 0x09 (le 32 rho.val).toArray)
  bits (littleNat fields.toArray) 576 ++ bits rho.val 255 ++ bits psi.val 255

def defined (p : Parameters) (s : Statement) (t : Transfer) : Prop :=
  let k := keys p t.spendingKey
  (hash p p.qIvk (bits k.authorizationPoint.extract.val 255 ++ bits k.nk.val 255)).isSome ∧
  ∀ j : Fin 2,
    let i := t.inputs j
    let ivk := if i.internal then k.internalIvk else k.externalIvk
    let pk := i.gd.scale (scalar ivk.val)
    let o := t.outputs j
    (hash p p.qNote (noteBits i.toOpening pk i.rho)).isSome ∧
    (hash p p.qNote (noteBits o.toOpening o.pk (s.nullifier j))).isSome

end Sequential

/-- Full circuit relation. Consensus and transaction checks such as duplicate
nullifier rejection, and the transcript binding of SigHash, are separate. -/
def opens (p : Parameters) (s : Statement) (t : Transfer) : Prop :=
  transferRules p s t ∧ Sequential.defined p s t

/-- The public statement admits a private transfer. -/
def valid (p : Parameters) (s : Statement) : Prop := ∃ t, opens p s t

instance (p : Point) : Decidable p.onCurve := by cases p <;> unfold Point.onCurve <;> infer_instance
instance (k : Keys) : Decidable k.valid := by unfold Keys.valid; infer_instance
instance (o : Opening) : Decidable o.valid := by unfold Opening.valid; infer_instance
instance (t : Transfer) (v : BitVec 64) : Decidable (t.balanced v) := by
  unfold Transfer.balanced; infer_instance
instance (p : Parameters) (s : Statement) (t : Transfer) : Decidable (transferRules p s t) := by
  unfold transferRules; infer_instance
instance (p : Parameters) (s : Statement) (t : Transfer) : Decidable (opens p s t) := by
  unfold opens Sequential.defined
  infer_instance

end RecoveryJoinSplit
