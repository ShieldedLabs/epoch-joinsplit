import Review.Circuit
import Proofs.Recovery.Check
import Review.Proof.Verifier
import Boundary.Witness

/-! Relate the four matrices to the packed witness, then decode a transfer. -/
noncomputable section
namespace Review
open Drift Ironwood Boundary
open Ironwood.BinaryR1CS (parity)
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 400000

/- The compiler pads each count to a power of two. `Dimensions` certifies
the counts below. Each packet or port holds 64 parallel equations.
The proof system later groups the witness words into 2^20 pairs of 128 bits. -/
abbrev witnessWords := 2^21
abbrev bitsPerWord := 64
abbrev gatePackets := 2^21
abbrev copyPorts := 2^17
abbrev lanes := 64

/-- Split an equation index into a lane and a packet or port. `flatten` maps
each valid bit reference to `64 * word + bit`. Out-of-range references read zero. -/
def toR1CS (C : Ironwood.R1CS.ChipCircuit) (d : Ironwood.Boundary.Dimensions C) :
    R1CS publicInputBits where
  witnessBits := witnessWords * bitsPerWord
  publicFits := by decide
  constraints := lanes * gatePackets
  copies := lanes * copyPorts
  a := unpack d.packets C.toInstance.a
  b := unpack d.packets C.toInstance.b
  c := unpack d.packets C.toInstance.c
  copy := unpack d.ports C.toInstance.copy
where
  unpack {m n : Nat} (size : m = n) (forms : Fin m → Ironwood.R1CS.PacketRow)
      (i : Fin (lanes * n)) :=
    let (lane, address) := finProdFinEquiv.symm i
    Ironwood.Boundary.flatten (forms (address.cast size.symm) lane)

private theorem prefix_eq (x : Security.Public) (j : Fin publicInputBits)
    (i : Fin (Composition.N * 128)) (h : j.val = i.val) :
    publicInput x j = publicBits x i := by
  unfold publicInput publicBits
  dsimp [publicInputBits, constantWordBits, statementBytes, bitsPerByte] at *
  rw [← h]
  split
  · rfl
  have size : j.val / 8 - 8 < (⟨x.toArray⟩ : ByteArray).size := by
    simp only [ByteArray.size, Vector.size_toArray]
    omega
  rw [getElem?_pos (⟨x.toArray⟩ : ByteArray) (j.val / 8 - 8) size, Option.getD_some]
  simp only [show (j.val - 64) / 8 = j.val / 8 - 8 by omega,
             show (j.val - 64) % 8 = j.val % 8 by omega]
  rfl

private def equationIndex (n : Nat) :
    (Fin lanes × Drift.Binary.Bits n) ≃ Fin (lanes * 2^n) :=
  (Equiv.prodCongr (Equiv.refl _) (Drift.Coding.index n)).trans finProdFinEquiv

variable {C : Ironwood.R1CS.ChipCircuit} (dims : Dimensions C)
variable (x : Security.Public) (w : Flat)

/-- The verifier key and the direct conversion enumerate the same equations. -/
theorem toR1CS_iff :
    (toR1CS C dims).Satisfies (publicInput x) w ↔
      (∀ j : Fin (Composition.N*128), j.val < 26*64 → w j = publicBits x j) ∧
      (∀ i j, (parity w ((key dims).a i j) && parity w ((key dims).b i j)) =
        parity w ((key dims).c i j)) ∧
      (∀ i j, parity w ((key dims).copy i j) = false) := by
  unfold R1CS.Satisfies
  apply and_congr
  · constructor
    · intro h j hj
      exact (h ⟨j.val, hj⟩).trans (prefix_eq x _ j rfl)
    · intro h j
      exact (h (j.castLE (toR1CS C dims).publicFits) j.isLt).trans (prefix_eq x j _ rfl).symm
  simp only [toR1CS, gatePackets, copyPorts, ← (equationIndex 21).forall_congr_right,
    ← (equationIndex 17).forall_congr_right, Prod.forall, BinaryR1CS.parity]
  simp only [toR1CS.unpack, equationIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

open Composition Inner in
/-- The proof system and Section 1 accept exactly the same witness bits.
This includes the constant word, the public bytes, all gates and all copies. -/
theorem solves_iff_satisfies (v : Packed) :
    Solves (binary dims x) v ↔
      (toR1CS C dims).Satisfies (publicInput x) (bits v) := by
  rw [solves_iff, toR1CS_iff]
  apply and_congr_left'
  constructor
  · intro pub j hj
    rw [publicBits_eq]
    exact pub.2 j (show j.val ≤ 26*64-1 by omega)
  · intro pub
    constructor
    · exact (pub ⟨0, by decide⟩ (by decide)).trans (by simp [publicBits])
    · intro j hj
      change j.val ≤ 26*64-1 at hj
      exact (pub j (by omega)).trans (congrFun (publicBits_eq x) j)

open Composition Inner in
theorem satisfies_iff (width : C.publicWords = 26) :
    (toR1CS C dims).Satisfies (publicInput x) w ↔
      C.Satisfies (Ironwood.R1CS.Circuit.JoinSplit.Public.packFor width x) (Boundary.words dims w) := by
  let v := Frobenius.pack gf128TraceBasis w
  have bits_eq : bits v = w := Frobenius.unpack_pack gf128TraceBasis w
  have same := solves_iff_satisfies dims x v
  rw [bits_eq] at same
  rw [← same]
  constructor
  · intro ok
    have h := Boundary.satisfies dims width x v ok
    rwa [bits_eq] at h
  intro sat
  have eq : unpackWords (Boundary.words dims w) = w := by
    funext j
    have bound : j.val/64 < C.numWords := by
      have : j.val < 2^20 * 128 := j.isLt
      rw [dims.words]
      omega
    simp only [unpackWords,Ironwood.R1CS.Witness.bit,dite_eq_left bound,Boundary.words]
    rw [Ironwood.R1CS.getLsbD_pack64 _ ⟨j.val%64,by omega⟩]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have h := statement_of_satisfies dims width x _ sat
  rw [eq] at h
  rw [solves_iff, bits_eq]
  exact ⟨h.1.2, h.2⟩

variable (cert : Certified C)

/-- Group the bits into 64-bit words. `TransferProof.transfer` reads the
private fields at offsets fixed by the certificate. -/
def decode (w : Flat) : IronwoodJoinSplit.AuxiliaryInput :=
  Recovery.transferOfWitness cert.certificate (Boundary.words cert.dimensions w)

/-- The layout alone fixes a list of 342 word positions sufficient to decode
any assignment, even one that fails the circuit constraints. -/
theorem decode_from_words :
    ∃ indices : List Nat, indices.length = 342 ∧
      ∀ w z : Flat, TransferWords.Same
        (Boundary.words cert.dimensions w) (Boundary.words cert.dimensions z) indices →
        decode cert w = decode cert z :=
  ⟨_, TransferWords.length cert.certificate.root.groups,
    fun _ _ h => TransferWords.transfer cert.certificate.root.groups h⟩

theorem circuit_sound (sat : (toR1CS C cert.dimensions).Satisfies (publicInput x) w) :
    IronwoodJoinSplit.Satisfies x (decode cert w) := by
  have hw := (satisfies_iff cert.dimensions x w cert.certificate.publicSize).mp sat
  obtain ⟨s, _, _, enc, _⟩ := Recovery.sound cert.certificate x _ hw
  refine ⟨s, enc, Recovery.transferOfWitness_opens cert.certificate s _ ?_⟩
  rwa [enc]

open Ironwood.R1CS.Circuit.JoinSplit RecoveryJoinSplit in
theorem circuit_complete (t : IronwoodJoinSplit.AuxiliaryInput)
    (valid : IronwoodJoinSplit.Satisfies x t) :
    ∃ w, (toR1CS C cert.dimensions).Satisfies (publicInput x) w ∧ decode cert w = t := by
  obtain ⟨s, rfl, rules⟩ := valid
  obtain ⟨v, sat, decoded⟩ := Recovery.openingComplete cert.certificate rules
  refine ⟨unpackWords v, (satisfies_iff cert.dimensions _ _ cert.certificate.publicSize).mpr ?_, ?_⟩
  · rwa [words_unpack]
  rw [decode, words_unpack]
  rw [Recovery.extract, TransferProof.decode, Statement.decode_encode] at decoded
  exact (Prod.mk.inj (Option.some.inj decoded)).2

theorem circuit_iff :
    (∃ w, (toR1CS C cert.dimensions).Satisfies (publicInput x) w) ↔
      ∃ t, IronwoodJoinSplit.Satisfies x t := by
  constructor
  · rintro ⟨v, sat⟩
    exact ⟨decode cert v, circuit_sound x v cert sat⟩
  · rintro ⟨t, valid⟩
    obtain ⟨v, sat, _⟩ := circuit_complete x cert t valid
    exact ⟨v, sat⟩

def checkedCircuit : CheckedCircuit (toR1CS C cert.dimensions) where
  decode := decode cert
  sound := fun x w => circuit_sound x w cert
  complete := fun x => circuit_complete x cert

/-- Check the certificate, dimensions and byte-for-byte match before exposing
any equations. The same projection is used by the proof system. -/
def readCircuit (path : System.FilePath) : IO (R1CS publicInputBits) := do
  let ⟨l, kernel⟩ ← checkedDimensions path
  return toR1CS l.circuit kernel.dimensions

/-- Invert a successful IO bind without assuming that the file exists. -/
theorem bind_ok {α β : Type} {read : IO α} {next : α → IO β} {before after b}
    (ok : (read >>= next) before = .ok b after) :
    ∃ a mid, read before = .ok a mid ∧ next a mid = .ok b after := by
  change EST.bind read next before = .ok b after at ok
  unfold EST.bind at ok
  cases h : read before with
  | error => simp [h] at ok
  | ok a mid => exact ⟨a, mid, rfl, by simpa [h] using ok⟩

theorem recovery_faithful : RecoveryBridge readCircuit := by
  intro before after k ok
  unfold readCircuit at ok
  obtain ⟨⟨_, cert⟩, _, _, eq⟩ := bind_ok ok
  change EST.Out.ok (toR1CS _ cert.dimensions) _ = EST.Out.ok k after at eq
  cases eq
  exact ⟨checkedCircuit cert⟩

end Review
