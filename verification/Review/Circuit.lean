import Security.Opening
import Proofs.Recovery.Check
import Review.Key

/-! # Does the Recovery circuit represent exactly the valid JoinSplit transfers?

Fix the 200 public bytes of a transaction. Sections 1 and 2 define two ways
to witness its validity. Section 3 says how the witnesses must correspond.
Section 4 identifies the circuit for which we prove that correspondence. -/
namespace Review
open Ironwood.Security RecoveryJoinSplit

/-! ## 1. When does a bit assignment satisfy a circuit?

This is binary R1CS with linear copy constraints. A witness `w` assigns a bit
to every position. Its first `p` bits must agree with the public input.

Each list selects witness bits. `dot` XORs them, giving zero for an empty list.
For each gate, the AND of the A and B results must equal the C result.
Each copy equation must XOR to zero, so a list `[i, j]` requires `w i = w j`. -/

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

/-! ## 2. When does a private transfer satisfy the JoinSplit specification?

Here the witness `t` contains a spending key, two inputs and two outputs.
The transfer must satisfy a statement `s` that encodes to exactly the bytes `x`.

`opens_iff` unfolds the definition. Follow `transferRules` in
`lean/Spec/RecoveryJoinSplit.lean` for the key, balance, membership, nullifier
and commitment checks. `Sequential.defined` requires all five Sinsemilla
hashes to be defined. These rules are independent of the circuit. -/

abbrev Spec.Witness := Transfer

def Spec.Satisfies (x : Public) (t : Spec.Witness) : Prop :=
  Opens x t

theorem opens_iff (x : Public) (t : Spec.Witness) :
    Spec.Satisfies x t ↔ ∃ s : Statement, s.encode = x ∧
      transferRules Orchard.parameters s t ∧ Sequential.defined Orchard.parameters s t :=
  Iff.rfl

/-! ## 3. When does a given circuit faithfully represent the specification?

Fix a circuit `k` and a decoder from bit assignments to transfers. For every
public input `x`, the set of transfers obtained by decoding the satisfying
assignments of `k` must equal the set of valid transfers for `x`.

* Soundness. Every satisfying `w` decodes to a valid transfer for the same `x`.
* Completeness. Every valid `t` has a satisfying `w` that decodes back to `t`.

`CheckedCircuit k` asks for one decoder and both proofs. For the Recovery
matrices, see `circuit_sound` and `circuit_complete` in
`verification/Review/Proof/Circuit.lean`. The theorem `circuit_iff` combines
them to show that a witness exists on one side exactly when it does on the other. -/

/-- Express the same public bytes as circuit bits. The first 64 bits encode
the constant one, followed by the bits of each byte of `x`, low bit first. -/
def publicInput (x : Public) (j : Fin (64 + 200 * 8)) : Bool :=
  if j.val < 64 then decide (j.val = 0)
  else
    let i := j.val - 64
    (x[i / 8]'(by omega)).toBitVec.getLsbD (i % 8)

structure CheckedCircuit (k : R1CS (64 + 200 * 8)) where
  decode : k.Witness → Spec.Witness
  sound : ∀ x w, k.Satisfies (publicInput x) w → Spec.Satisfies x (decode w)
  complete : ∀ x t, Spec.Satisfies x t → ∃ w, k.Satisfies (publicInput x) w ∧ decode w = t

/-! ## 4. Which circuit do the proofs cover?

`loadRecovery` compiles and certifies the Recovery layout. At runtime the
checker requires its encoding to match `circuits/recovery.iwk` byte for byte.
`RecoveryBridge` applies Section 3 to the matrices of that certified layout. -/

def loadRecovery := checkedDimensions "circuits/recovery.iwk"

/-- Give each equation a single index in its own matrix. The gate and copy
equations use the same witness and keep their separate index ranges. -/
noncomputable def Key.r1cs (k : Key) : R1CS (64 + 200 * 8) where
  witnessBits := Ironwood.Composition.N * 128
  publicFits := by decide
  constraints := 64 * 2^21
  copies := 64 * 2^17
  a := linearize k.a
  b := linearize k.b
  c := linearize k.c
  copy := linearize k.copy

/-- In `Review/Proof/Circuit.lean`, `checkedCircuit` supplies the decoder and
both proofs. `loadCircuit` applies it to the certificate from `loadRecovery`. -/
abbrev RecoveryBridge {C : Ironwood.R1CS.ChipCircuit} (cert : Ironwood.Boundary.Certified C) :=
  CheckedCircuit (key cert.dimensions).r1cs

end Review
