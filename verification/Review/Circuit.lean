import Security.Opening

/-! # Recovery JoinSplit

For the same 200 public bytes, do satisfying bit assignments decode to
exactly the transfers allowed by the specification?

Here “specification” means our Lean model of the proposed IronwoodJoinSplit
with a spending key. Lean proves the circuit faithful to this model.
Reviewers must compare it with the sources in Section 2. The only import
is `Security.Opening`.

| All four sections | Definition lines | Parameter lines |
| --- | ---: | ---: |
| This file | 41 | 0 |
| Specification | 317 | 1,125 |
| Total | 358 | 1,125 |

`./check security` counts distinct definition lines in the claim, excluding
proofs, comments, blank lines and libraries. This count covers the circuit
claim. It excludes the reader and decoder implementations, the proof system
and the separate Rust correspondence checks. -/
namespace Review
open Ironwood.Security RecoveryJoinSplit

/-! ## 1. What is the constraint system?

Binary R1CS with linear copy constraints. The witness `w` is a bit string
whose first `p` bits must match the public input.

`dot` XORs the bits selected by a list of indices. Each gate requires
`(dot A && dot B) = dot C`. Each copy list must XOR to zero, so `[i, j]`
requires `w i = w j`. -/

structure R1CS (p : Nat) where
  witnessBits : Nat
  publicFits : p ≤ witnessBits
  constraints : Nat
  copies : Nat
  (a b c : Fin constraints → List (Fin witnessBits))
  copy : Fin copies → List (Fin witnessBits)

abbrev R1CS.Witness {p : Nat} (k : R1CS p) :=
  Fin k.witnessBits → Bool

def R1CS.Satisfies {p : Nat} (k : R1CS p) (x : Fin p → Bool) (w : k.Witness) : Prop :=
  let dot := fun indices => List.foldr (fun j b => w j ^^ b) false indices
  (∀ j : Fin p, w (j.castLE k.publicFits) = x j) ∧
  (∀ i, (dot (k.a i) && dot (k.b i)) = dot (k.c i)) ∧
  (∀ i, dot (k.copy i) = false)

/-! ## 2. What is the IronwoodJoinSplit statement?

The primary input is a public statement `s`. `Statement.encode` writes the
anchor (32 bytes), two nullifiers (64), two commitment coordinates (64),
net value (8) and signature hash (32), giving 200 bytes `x` in that order.

The auxiliary input is the private witness `t`, a transfer with a spending
key, two inputs and two outputs.

In `lean/Spec/RecoveryJoinSplit.lean`, `transferRules` checks keys, balance,
membership, nullifiers and commitments. `Sequential.defined` requires all
five Sinsemilla hashes to be defined.

The model draws on several sources.

* [PQZcash](https://github.com/zcash/pqzcash/blob/a838768cff970964b0154b5191ad771b3d198c82/ragu-pcs/statement-ironwood-joinsplit.md)
  describes the proposed transfer in a [cost model](https://zcash.github.io/pqzcash/interim-pq-protocol/shielded/ironwood-joinsplit.html#the-statement).
  The page states, “It is not a specification.”
* [ZIP 2005](https://zips.z.cash/zip-2005) supplies the key and note derivations.
* [Orchard recovery](https://github.com/zcash/orchard/blob/b1914ed266ba738fe560aa1ad8272015daef4d0f/src/circuit/recovery.rs#L39-L66)
  uses BLAKE3 for the rehashed tree and specifies when Sinsemilla is defined
  with its [Halo 2 gadget](https://github.com/zcash/halo2/blob/687299c0d0002c7cc9521eb68eef061ad8ff9f05/halo2_gadgets/src/ecc/chip/complete_curve.rs#L233-L395). -/

abbrev IronwoodJoinSplit.AuxiliaryInput := Transfer

def IronwoodJoinSplit.Satisfies (x : Public) (t : IronwoodJoinSplit.AuxiliaryInput) : Prop :=
  Opens x t

theorem IronwoodJoinSplit.satisfies_iff (x : Public) (t : IronwoodJoinSplit.AuxiliaryInput) :
    IronwoodJoinSplit.Satisfies x t ↔ ∃ s : Statement, s.encode = x ∧
      transferRules Orchard.parameters s t ∧ Sequential.defined Orchard.parameters s t :=
  Iff.rfl

/-! ## 3. When is a circuit faithful to the specification?

A single decoder must meet both conditions for every public input `x`.

* Soundness. Every satisfying bit assignment decodes to a valid transfer for `x`.
* Completeness. Every valid transfer for `x` has a satisfying assignment that
  decodes back to that transfer. -/

abbrev constantWordBits := 64
abbrev statementBytes := 200
abbrev bitsPerByte := 8
abbrev publicInputBits := constantWordBits + statementBytes * bitsPerByte

/-- Return bit `j` of the public prefix. The first word encodes 1 so gates
can select bit 0 for a constant one. Bits 1 through 63 are zero. The 200
statement bytes follow, low bit first within each byte. Together they
occupy the first 208 bytes (1,664 bits) of the witness. -/
def publicInput (x : Public) (j : Fin publicInputBits) : Bool :=
  if j.val < constantWordBits then decide (j.val = 0)
  else
    let statementBit := j.val - constantWordBits
    let byteIndex := statementBit / bitsPerByte
    let bitInByte := statementBit % bitsPerByte
    have inBounds : byteIndex < statementBytes := by
      dsimp [byteIndex, statementBit, publicInputBits, constantWordBits, statementBytes, bitsPerByte] at *
      omega
    (x[byteIndex]'inBounds).toBitVec.getLsbD bitInByte

structure CheckedCircuit (k : R1CS publicInputBits) where
  decode : k.Witness → IronwoodJoinSplit.AuxiliaryInput
  sound : ∀ x w, k.Satisfies (publicInput x) w →
    IronwoodJoinSplit.Satisfies x (decode w)
  complete : ∀ x t, IronwoodJoinSplit.Satisfies x t →
    ∃ w, k.Satisfies (publicInput x) w ∧ decode w = t

/-! ## 4. Is the Recovery circuit faithful to the specification?

For every successful read of this file, the returned matrices have a
decoder satisfying both parts of Section 3. The theorem `recovery_faithful`
in `Review/Proof/Circuit.lean` proves this for the concrete `readCircuit`.

Two proofs connect this claim to the proof system.
* `loadSession_reads_circuit` in `Review/ProofSystem.lean` proves that a
  successful session uses exactly the matrices returned by this read.
* `solves_iff_satisfies` in `Review/Proof/Circuit.lean` proves that the
  proof system's witness relation agrees with Section 1 on every assignment,
  including the public prefix and copy constraints.

`decode` unpacks a transfer already present in the witness. The certified
layout fixes where to read the spending key, two input notes and two output
notes. For each input, the decoder assembles its position from 32 direction
bits and copies the 32 sibling hashes. It performs no search or hashing.
See `TransferProof.transfer` in `lean/Proofs/Transaction/Transfer.lean`.

342 fixed 64-bit words suffice. Four hold the key. Each input uses 18 for
the note and 130 for its path, and each output uses 21. `decode_from_words`
proves that assignments agreeing on these words decode identically.
This bounds the witness data needed. It gives no runtime bound. -/

def recoveryFile : System.FilePath := "circuits/recovery.iwk"

/-- `.ok` means the read succeeded. `before` and `after` are the IO states. -/
def RecoveryBridge (readCircuit : System.FilePath → IO (R1CS publicInputBits)) : Prop :=
  ∀ before after k, readCircuit recoveryFile before = .ok k after →
    Nonempty (CheckedCircuit k)

end Review
