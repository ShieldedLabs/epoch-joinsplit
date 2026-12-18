import Review.Circuit
import Review.Proof.Verifier
import Boundary.Witness
import Proofs.Recovery.Check

/-! Interpret the verifier's four matrices as ordinary binary R1CS. -/
noncomputable section
namespace Review
open Drift Ironwood Boundary
open Ironwood.BinaryR1CS (parity)
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 400000

private abbrev Index (n : Nat) := Fin 64 × Binary.Bits n

private def linearIndex (n : Nat) : Index n ≃ Fin (64 * 2^n) :=
  (Equiv.prodCongr (Equiv.refl _) (Coding.index n)).trans finProdFinEquiv

private def constraintIndex :
    (Index 21 ⊕ Index 17) ≃ Fin (64 * 2^21 + 64 * 2^17) :=
  (Equiv.sumCongr (linearIndex 21) (linearIndex 17)).trans finSumFinEquiv

private def combine (gates : Matrix 21) (copies : Matrix 17) :=
  Sum.elim (Function.uncurry gates) (Function.uncurry copies) ∘ constraintIndex.symm

/-- A copy parity D·w = 0 becomes the rank-one equation 0 · 0 = D·w.
Both kinds of constraint use the original witness with no extra bits. -/
def Key.r1cs (k : Key) : R1CS (64 + 200 * 8) where
  witnessBits := Composition.N * 128
  publicFits := by decide
  constraints := 64 * 2^21 + 64 * 2^17
  a := combine k.a (fun _ _ => [])
  b := combine k.b (fun _ _ => [])
  c := combine k.c k.copy

private theorem prefix_eq (x : Security.Public) (j : Fin (64 + 200 * 8))
    (i : Fin (Composition.N * 128)) (h : j.val = i.val) :
    publicInput x j = publicBits x i := by
  unfold publicInput publicBits
  rw [← h]
  split
  · rfl
  have size : j.val / 8 - 8 < (⟨x.toArray⟩ : ByteArray).size := by
    simp only [ByteArray.size, Vector.size_toArray]
    omega
  rw [getElem?_pos (⟨x.toArray⟩ : ByteArray) (j.val / 8 - 8) size, Option.getD_some]
  dsimp only
  simp only [show (j.val - 64) / 8 = j.val / 8 - 8 by omega,
             show (j.val - 64) % 8 = j.val % 8 by omega]
  rfl

theorem Key.r1cs_iff (k : Key) (x : Security.Public) (w : Flat) :
    k.r1cs.Satisfies (publicInput x) w ↔
      (∀ j : Fin (Composition.N*128), j.val < 26*64 → w j = publicBits x j) ∧
      (∀ i j, (parity w (k.a i j) && parity w (k.b i j)) = parity w (k.c i j)) ∧
      (∀ i j, parity w (k.copy i j) = false) := by
  unfold R1CS.Satisfies
  apply and_congr
  · constructor
    · intro h j hj
      exact (h ⟨j.val, hj⟩).trans (prefix_eq x _ j rfl)
    · intro h j
      exact (h (j.castLE k.r1cs.publicFits) j.isLt).trans (prefix_eq x j _ rfl).symm
  simp only [Key.r1cs]
  rw [← constraintIndex.forall_congr_right]
  simp only [combine, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, Function.uncurry,
    BinaryR1CS.parity, List.foldr_nil, Bool.false_and, eq_comm (a := false)]

variable {C : Ironwood.R1CS.ChipCircuit} (dims : Dimensions C)
variable (x : Security.Public) (w : Flat)

open Composition Inner in
theorem satisfies_iff (width : C.publicWords = 26) :
    (key dims).r1cs.Satisfies (publicInput x) w ↔
      C.Satisfies (Ironwood.R1CS.Circuit.JoinSplit.Public.packFor width x) (Boundary.words dims w) := by
  rw [Key.r1cs_iff]
  let v := Frobenius.pack gf128TraceBasis w
  have bits_eq : bits v = w := Frobenius.unpack_pack gf128TraceBasis w
  constructor
  · rintro ⟨pub,gates,copies⟩
    have ok : Solves (binary dims x) v := by
      rw [solves_iff,bits_eq]
      refine ⟨⟨?_,?_⟩,gates,copies⟩
      · exact (pub ⟨0, by decide⟩ (by decide)).trans (by simp [publicBits])
      · intro j hj
        change j.val ≤ 26*64-1 at hj
        exact (pub j (by omega)).trans (congrFun (publicBits_eq x) j)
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
  refine ⟨?_,h.2⟩
  intro j hj
  rw [publicBits_eq]
  exact h.1.2.2 j (show j.val ≤ 26*64-1 by omega)

variable (cert : Certified C)

def decode (w : Flat) : RecoveryJoinSplit.Transfer :=
  Recovery.transferOfWitness cert.certificate (Boundary.words cert.dimensions w)

theorem circuit_sound (sat : (key cert.dimensions).r1cs.Satisfies (publicInput x) w) :
    Security.Opens x (decode cert w) := by
  have hw := (satisfies_iff cert.dimensions x w cert.certificate.publicSize).mp sat
  obtain ⟨s, _, _, enc, _⟩ := Recovery.sound cert.certificate x _ hw
  refine ⟨s, enc, Recovery.transferOfWitness_opens cert.certificate s _ ?_⟩
  rwa [enc]

open Ironwood.R1CS.Circuit.JoinSplit RecoveryJoinSplit in
theorem circuit_complete (t : Transfer) (valid : Security.Opens x t) :
    ∃ w, (key cert.dimensions).r1cs.Satisfies (publicInput x) w ∧ decode cert w = t := by
  obtain ⟨s, rfl, rules⟩ := valid
  obtain ⟨v, sat, decoded⟩ := Recovery.openingComplete cert.certificate rules
  refine ⟨unpackWords v, (satisfies_iff cert.dimensions _ _ cert.certificate.publicSize).mpr ?_, ?_⟩
  · rwa [words_unpack]
  rw [decode, words_unpack]
  rw [Recovery.extract, TransferProof.decode, Statement.decode_encode] at decoded
  exact (Prod.mk.inj (Option.some.inj decoded)).2

theorem circuit_iff :
    (∃ w, (key cert.dimensions).r1cs.Satisfies (publicInput x) w) ↔ ∃ t, Security.Opens x t := by
  constructor
  · rintro ⟨v, sat⟩
    exact ⟨decode cert v, circuit_sound x v cert sat⟩
  · rintro ⟨t, valid⟩
    obtain ⟨v, sat, _⟩ := circuit_complete x cert t valid
    exact ⟨v, sat⟩

def checkedCircuit : CheckedCircuit (key cert.dimensions).r1cs where
  decode := decode cert
  sound := fun x w => circuit_sound x w cert
  complete := fun x => circuit_complete x cert

def loadCircuit : IO (Σ k, CheckedCircuit k) := do
  let ⟨_, cert⟩ ← checkedDimensions
  return ⟨_, checkedCircuit cert⟩

end Review
