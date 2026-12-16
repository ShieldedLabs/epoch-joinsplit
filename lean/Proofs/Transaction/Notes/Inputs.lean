import Proofs.Transaction.Notes.Encoding

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteInput
open PackedAdder PoseidonProof PositionalPorts RecoveryBlake2 HashBased RecoveryJoinSplit
open Epoch.Certified.Action (readBytes)

structure Pins where
  gd : PointPins
  pk : PointPins
  value : Nat
  rho : Nat
  seed : Nat

def Pins.pin (s : Pins) (k : Nat) :=
  if k<256 then s.gd.pin k else if k<512 then s.pk.pin (k-256) else if k<576 then s.value+(k-512)
  else if k<831 then s.rho+(k-576) else s.seed+(k-831)

def Pins.check (s : Pins) (a : ChildUse) (C : ChipCircuit) (ix : PortIndex) :=
  a.check C ix && a.site.args.size == 1087 &&
    (List.range 1087).all (fun k => a.source k == wire a.parent a.parentIndex (s.pin k))

def amount (w : Nat → Bool) (pin : Nat) := decode w (consecutive pin) 64

def fields (gd pk : Point) (v : BitVec 64) : Bytes 72 := gd.encode ++ pk.encode ++ le 8 v.toNat

/-- The independent note specification consumes 72 bytes before rho and psi.
The same 576 physical bits feed the note's randomness PRF and its hash. -/
structure Arguments (s : Pins) (caller note : Nat → Bool) (gd pk : Point) : Prop where
  payload : readBytes note 1 72 = fields gd pk (amount caller s.value)
  rho : natAt note 577 = natAt caller s.rho
  seed : readBytes note 832 32 = readBytes caller s.seed 32

theorem arguments {C : ChipCircuit} {pub W} (sat : C.Satisfies pub W) {s : Pins} {a : ChildUse} {ix}
    (link : s.check a C ix) {gd pk : Point} (hd : s.gd.Holds (a.parent.pinVal W a.parentIndex) gd)
    (hp : s.pk.Holds (a.parent.pinVal W a.parentIndex) pk) :
    Arguments s (a.parent.pinVal W a.parentIndex) (a.child.pinVal W a.childIndex) gd pk := by
  simp only [Pins.check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,and_assoc] at link
  obtain ⟨ok,size,source⟩ := link
  let w := a.parent.pinVal W a.parentIndex
  let z := a.child.pinVal W a.childIndex
  have lane (k : Nat) (hk : k<1087) : z (1+k) = w (s.pin k) := by
    have h := arithmeticInput sat ok (i := k) (by omega)
    rw [source k hk] at h
    simpa only [z,w,wire,eval,ChipGroup.pinVal,Bool.xor_false] using h
  change Arguments s w z gd pk
  constructor
  · apply Path.bytesEq
    intro k hk
    change k<576 at hk
    rw [Path.readBit _ _ _ _ hk,fields,bytes_append]
    by_cases pair : k<512
    · rw [ite_eq_left pair,bytes_append]
      by_cases left : k<256
      · rw [ite_eq_left left,lane k (by omega)]
        simpa only [Pins.pin,ite_eq_left left] using PointPins.bit hd ⟨k,left⟩
      · rw [ite_eq_right left,lane k (by omega)]
        simpa only [Pins.pin,ite_eq_right left,ite_eq_left pair] using PointPins.bit hp ⟨k-256,by omega⟩
    · rw [ite_eq_right pair,lane k (by omega),le_bit 8 _ (amount w s.value).isLt]
      have hi : k-512<64 := by omega
      simp only [Pins.pin,ite_eq_right (show ¬k<256 by omega),ite_eq_right pair,ite_eq_left hk,
        amount,BitVec.testBit_toNat,decode_bit _ _ hi,consecutive,parity,Bool.xor_false]
  · apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Canonical.value,decode_bit _ _ hi,consecutive,parity,Bool.xor_false]
    have h := lane (576+i) (by omega)
    simpa [Pins.pin,show ¬576+i < 256 by omega,show ¬576+i < 512 by omega,show 576+i < 831 by omega,← Nat.add_assoc] using h
  · apply Path.bytesEq
    intro k hk
    rw [Path.readBit _ _ _ _ hk,Path.readBit _ _ _ _ hk]
    have h := lane (831+k) (by omega)
    simpa [Pins.pin,show ¬831+k < 256 by omega,show ¬831+k < 512 by omega,show ¬831+k < 576 by omega,← Nat.add_assoc] using h

/-- Frame ABI used by the two note invocations per transfer side. -/
def input : Pins := ⟨⟨769,1025⟩,⟨4928,5183⟩,4097,4161,3841⟩
def output : Pins := ⟨⟨257,513⟩,⟨3329,3585⟩,6657,1,6401⟩

end Ironwood.R1CS.Circuit.JoinSplit.NoteInput
