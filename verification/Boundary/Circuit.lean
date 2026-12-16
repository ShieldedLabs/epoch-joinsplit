import Security.Verifier
import Proofs.Recovery.Soundness
import Proofs.Recovery.Dimensions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi
import Ironwood.Composition.Layout

/-! Interpret the very same certified chip circuit as a binary instance.
References outside a word or outside the witness read false in Model.lean.
Filtering them BEFORE flattening prevents an out-of-range lane from aliasing
the next word. Multiplicities in a form are preserved. -/
noncomputable section
namespace Ironwood.Boundary
open R1CS R1CS.Circuit.JoinSplit Ironwood.Composition
open DriftLab.Binary

/-- Little-endian coefficient indices for packets and ports. -/
def bitIndex (t : ℕ) : Bits t ≃ Fin (2^t) :=
  ((Equiv.refl _).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

abbrev Flat := Bits (N*128)

def address (r : BitRef) : Option (Fin (N*128)) :=
  if h : r.word < 2^21 ∧ r.bit < 64 then some ⟨64*r.word + r.bit, by unfold N; omega⟩
  else none

def flatten (f : BitForm) := f.toList.filterMap address

variable {C : ChipCircuit} (d : Dimensions C)

def words (w : Flat) : Witness C.numWords := fun i =>
  pack64 fun k => w ⟨64*i.val + k.val, by have := d.words; unfold N; omega⟩

theorem read (w : Flat) (r : BitRef) :
    (words d w).bit r.word r.bit = ((address r).map w).getD false := by
  by_cases a : r.word < C.numWords
  · have b : r.word < 2^21 := d.words ▸ a
    rw [Witness.bit,dite_eq_left a]
    by_cases c : r.bit < 64
    · rw [address,dite_eq_left ⟨b,c⟩]
      exact getLsbD_pack64 _ ⟨r.bit,c⟩
    · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt c),address,c]
  · have b : ¬r.word < 2^21 := d.words ▸ a
    simp only [Witness.bit,dite_eq_right a,address,dite_eq_right (not_and_of_not_left _ b)]; rfl

theorem parity (w : Flat) (f : BitForm) :
    evalBitForm (words d w) f = DriftLab.R1CS.parity w (flatten f) := by
  rw [evalBitForm,← Array.foldl_toList,DriftLab.R1CS.parity,flatten]
  suffices ∀ (l : List BitRef) (b : Bool),
      l.foldl (fun acc r => acc ^^ (words d w).bit r.word r.bit) b =
      (b ^^ DriftLab.R1CS.parity w (l.filterMap address)) by
    simpa only [Bool.false_xor,DriftLab.R1CS.parity] using this f.toList false
  intro l
  induction l with
  | nil => simp [DriftLab.R1CS.parity]
  | cons r l ih =>
    intro b
    rw [List.foldl_cons,ih,read,List.filterMap_cons]
    cases address r <;> simp [DriftLab.R1CS.parity]

def packets : Bits (7+10+4) ≃ Fin C.numPackets :=
  (bitIndex _).trans (finCongr d.packets.symm)

def ports : Bits (7+10) ≃ Fin C.numPorts :=
  (bitIndex _).trans (finCongr d.ports.symm)

def binary (x : Security.Public) : Composition.Circuit where
  lastPublic := ⟨26*64-1,by decide⟩
  publicBits _ j := (Public.pack x).bit (j.val/64) (j.val%64)
  a k i := flatten (C.toInstance.a (packets d i) k)
  b k i := flatten (C.toInstance.b (packets d i) k)
  c k i := flatten (C.toInstance.c (packets d i) k)
  copy k i := flatten (C.toInstance.copy (ports d i) k)

theorem publicPrefix (x : Security.Public) : Layout.Public (binary d x) := by
  refine ⟨rfl,?_⟩
  change (Public.pack x).bit 0 0 = true
  simp [Witness.bit, Public.pack]

theorem publicHolds (size : C.publicWords = 26) (x : Security.Public) (w : Flat)
    (ok : DriftLab.R1CS.publicHolds (binary d x) () w) :
    C.toInstance.PublicHolds (Public.packFor size x) (words d w) := by
  have enough : C.publicWords ≤ C.numWords := by rw [size,d.words]; decide
  refine ⟨show 0 < C.publicWords by omega,enough,?_,?_⟩
  · erw [read d w ⟨0,0⟩]
    exact ok.1
  intro i
  have bound : i.val < 26 := size ▸ i.isLt
  have valid : i.val < C.numWords := i.isLt.trans_le enough
  erw [dite_eq_left valid]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let j : Fin (N*128) := ⟨64*i.val+k, by unfold N; omega⟩
  have e := ok.2 j (show j.val ≤ 26*64-1 by dsimp [j]; omega)
  change w j = (Public.pack x).bit (j.val/64) (j.val%64) at e
  rw [show j.val/64 = i.val by dsimp [j]; omega,
      show j.val%64 = k by dsimp [j]; omega,Witness.bit,dite_eq_left bound] at e
  exact (getLsbD_pack64 _ ⟨k,hk⟩).trans e

theorem lane (w : Flat) (f : PacketRow) (k : Fin 64) :
    (evalPacketRow (words d w) f).getLsbD k.val =
    DriftLab.R1CS.parity w (flatten (f k)) :=
  (evalPacketRow_getLsbD _ _ k).trans (parity d w _)

theorem satisfies (size : C.publicWords = 26) (x : Security.Public) (w : Packed)
    (sol : Solves (binary d x) w) :
    C.Satisfies (Public.packFor size x) (words d (bits w)) := by
  obtain ⟨pub,gates,copies⟩ := (solves_iff _ _).mp sol
  refine ⟨publicHolds d size x _ pub,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := (packets d).surjective j
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and]
    let l := lane d (bits w)
    let u : Fin 64 := ⟨k,hk⟩
    let idx := packets d i
    exact (congrArg₂ Bool.and (l (C.toInstance.a idx) u) (l (C.toInstance.b idx) u)).trans
      ((gates u i).trans (l (C.toInstance.c idx) u).symm)
  · intro j
    obtain ⟨i,rfl⟩ := (ports d).surjective j
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_zero]
    exact (lane d (bits w) (C.toInstance.copy (ports d i)) ⟨k,hk⟩).trans (copies ⟨k,hk⟩ i)

def decode (cert : Recovery.Certificate C) (x : Security.Public) (w : Packed) :=
  (Recovery.extract cert x (words d (bits w))).map Prod.snd

theorem opens (cert : Recovery.Certificate C) (x : Security.Public) (w : Packed)
    (sol : Solves (binary d x) w) :
    ∃ t, decode d cert x w = some t ∧ Security.Opens x t := by
  obtain ⟨s,t,decoded,encoded,valid⟩ := Recovery.sound cert x _
    (satisfies d cert.publicSize x w sol)
  exact ⟨t,by rw [decode,decoded]; rfl,s,encoded,valid⟩

end Ironwood.Boundary
