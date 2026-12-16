import Proofs.Transaction.Public.LittleEndian
import Proofs.Transaction.Public.Publication
import Proofs.Transaction.Membership.Correctness
import Proofs.Transaction.Public.StatementCodec

namespace Ironwood.R1CS.Circuit.JoinSplit.Public
open HashBased RecoveryJoinSplit

def unpack (words : Witness 26) : Bytes 200 := Vector.ofFn fun i =>
  laneByte (words ⟨1+i.val/8, by omega⟩) (i.val%8)

theorem unpack_pack (bytes : Bytes 200) : unpack (pack bytes) = bytes := by
  ext i hi
  simp only [unpack,Vector.getElem_ofFn,pack,Nat.add_eq_zero_iff,Nat.one_ne_zero,false_and,
    ↓reduceIte,Nat.add_sub_cancel_left]
  rw [readLe64_lane _ _ ⟨i%8, by omega⟩, Nat.div_add_mod]
  have h : i < (ByteArray.mk bytes.toArray).size := by change i < bytes.toArray.size; simpa using hi
  simp [getElem?_pos (ByteArray.mk bytes.toArray) i h]
  rfl

theorem pack_injective : Function.Injective pack :=
  Function.LeftInverse.injective unpack_pack

/-- Each bit used by a frame at this public offset is the bit in the
corresponding verifier byte, including the bytes of SigHash. -/
theorem pack_bit (bytes : Bytes 200) (k : Fin 1600) :
    (pack bytes).bit (1+k.val/64) (k.val%64) =
      (bytes[k.val/8]'(by omega)).toBitVec.getLsbD (k.val%8) := by
  have hi : k.val/8 < 200 := by omega
  have h := congrArg (fun x : UInt8 => x.toBitVec.getLsbD (k.val%8))
    (congrArg (fun b : Bytes 200 => b[k.val/8]) (unpack_pack bytes))
  simp only [unpack,Vector.getElem_ofFn,laneByte,BitVec.getLsbD_extractLsb',
    decide_eq_true (show k.val%8 < 8 by omega),Bool.true_and] at h
  simp only [show k.val / 8 / 8 = k.val/64 by omega,
    show 8 * (k.val/8%8) + k.val%8 = k.val%64 by omega] at h
  simpa only [Witness.bit,dite_eq_left (show 1+k.val/64 < 26 by omega)] using h

theorem prefixBitOfPublic {C : ChipCircuit} (size : C.publicWords = 26) (bytes : Bytes 200)
    {W : Witness C.numWords} (pub : C.toInstance.PublicHolds (packFor size bytes) W)
    (start k : Nat) (bound : start+k < 1600) :
    BitRefValue W (publicBus start k) = (bytes[(start+k)/8]'(by omega)).toBitVec.getLsbD ((start+k)%8) := by
  let i := start+k
  have pubBound : 1+i/64 < C.publicWords := by rw [size]; omega
  have valid : 1+i/64 < C.numWords := Nat.lt_of_lt_of_le pubBound pub.2.1
  have h := pub.2.2.2 ⟨1+i/64,pubBound⟩
  change (if h : 1+i/64 < C.numWords then W ⟨_,h⟩ else 0#64) = _ at h
  rw [dite_eq_left valid] at h
  have bits := congrArg (fun u : Word => u.getLsbD (i%64)) h
  change W.bit (1+i/64) (i%64) = _
  rw [Witness.bit,dite_eq_left valid,bits]
  simp only [packFor]
  simpa only [Witness.bit,dite_eq_left (show 1+i/64 < 26 by omega)]
    using pack_bit bytes ⟨i,bound⟩

theorem prefixBit {C : ChipCircuit} (size : C.publicWords = 26) (bytes : Bytes 200)
    {W : Witness C.numWords} (sat : C.Satisfies (packFor size bytes) W)
    (start k : Nat) (bound : start+k < 1600) :
    BitRefValue W (publicBus start k) = (bytes[(start+k)/8]'(by omega)).toBitVec.getLsbD ((start+k)%8) :=
  prefixBitOfPublic size bytes sat.1 start k bound

/-- All four note fields as consumed by the verifier, including each zero top bit. -/
theorem published {C : ChipCircuit} (size : C.publicWords = 26) (bytes : Bytes 200)
    {W : Witness C.numWords} (sat : C.Satisfies (packFor size bytes) W)
    {copy : Copies} {g : RootGroups} (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (checked : checkPublished C copy g) (root : g.root ∈ C.groups.toList) (active : 0 < g.root.invocations)
    (f : Published) (j : Fin 2) (k : Fin 256) :
    (bytes[(f.start j+k.val)/8]'(by cases f <;> simp [Published.start] <;> omega)).toBitVec.getLsbD
      ((f.start j+k.val)%8) = if k.val < 255 then BitRefValue W (f.producer g j k.val) else false :=
  (prefixBit size bytes sat (f.start j) k.val (by cases f <;> simp [Published.start] <;> omega)).symm.trans
    (publishedBit_sound layout checked root active sat f j k.val k.isLt)

private theorem anchorByte (s : Statement) (i : Fin 32) :
    s.encode[i.val] = s.anchor[i.val] := by
  unfold Statement.encode
  repeat rw [Vector.getElem_append_left (by omega)]

attribute [local irreducible] Statement.encode pack Path.publicAnchor

theorem anchor (s : Statement) {n : Nat} (size : n = 26) :
    Path.publicAnchor (packFor size s.encode) = s.anchor := by
  subst n
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have lane := Epoch.Certified.Action.byteBit
    (fun k => (pack s.encode).bit (1+k/64) (k%64)) 0 32 ⟨i,hi⟩ ⟨j,hj⟩
  unfold Path.publicAnchor
  change (Epoch.Certified.Action.readBytes (fun k => (pack s.encode).bit (1+k/64) (k%64)) 0 32)[i].toBitVec.getLsbD j = _ at lane
  change (Epoch.Certified.Action.readBytes (fun k => (pack s.encode).bit (1+k/64) (k%64)) 0 32)[i].toBitVec.getLsbD j = _
  rw [lane]
  simp only [Nat.zero_add]
  have b := pack_bit s.encode ⟨8*i+j,by omega⟩
  simp only [show (8*i+j)/8 = i by omega,show (8*i+j)%8 = j by omega] at b
  exact b.trans (congrArg (fun v : UInt8 => v.toBitVec.getLsbD j) (anchorByte s ⟨i,hi⟩))

private theorem netByte (s : Statement) (i : Fin 8) :
    s.encode[160+i.val] = (le 8 s.net.toNat)[i.val] := by
  unfold Statement.encode
  rw [Vector.getElem_append_left (by omega),Vector.getElem_append_right (by omega) (by omega)]
  simp

/-- The signed balance word used by the root is the spec's signed net value. -/
theorem netWord (s : Statement) {n : Nat} (size : n = 26) :
    wordAt (packFor size s.encode) 21 = s.net := by
  subst n
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hb := pack_bit s.encode ⟨1280+k,by omega⟩
  have index : (1280+k)/8 = 160+k/8 := by omega
  simp only [show 1+(1280+k)/64 = 21 by omega,show (1280+k)%64 = k by omega,
    index,show (1280+k)%8 = k%8 by omega] at hb
  rw [netByte s ⟨k/8,by omega⟩] at hb
  simp only [le,Vector.getElem_ofFn] at hb
  change (pack s.encode).bit 21 k =
    (BitVec.ofNat 8 (s.net.toNat >>> (8*(k/8)))).getLsbD (k%8) at hb
  simpa only [Witness.bit,wordAt,packFor,dite_eq_left (by decide : 21 < 26),
    BitVec.getLsbD_ofNat,decide_eq_true (show k%8 < 8 by omega),Bool.true_and,
    Nat.testBit_shiftRight,Nat.div_add_mod,BitVec.testBit_toNat] using hb

private def fieldValue (s : Statement) (f : Published) (j : Fin 2) : Base :=
  match f with
  | .nullifier => s.nullifier j
  | .commitment => s.commitmentX j

private theorem fieldByte (s : Statement) (f : Published) (j : Fin 2) (i : Fin 32) :
    s.encode[(f.start j)/8+i.val]'(by cases f <;> simp [Published.start] <;> omega) =
      (le 32 (fieldValue s f j).val)[i.val] := by
  unfold Statement.encode
  cases f <;> fin_cases j
  all_goals
    simp only [Published.start,fieldValue,Nat.reduceAdd,
      Nat.reduceMul,Nat.reduceDiv]
    repeat first
      | rw [Vector.getElem_append_left (by omega)]
      | rw [Vector.getElem_append_right (by omega) (by omega)]
    simp

/-- Every one of the 255 bits returned by the input/output frame agrees with
the corresponding independently typed nullifier or commitment coordinate. -/
theorem fieldBit {C : ChipCircuit} (size : C.publicWords = 26) (s : Statement)
    {W : Witness C.numWords} (sat : C.Satisfies (packFor size s.encode) W)
    {copy : Copies} {g : RootGroups} (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (checked : checkPublished C copy g) (root : g.root ∈ C.groups.toList) (active : 0 < g.root.invocations)
    (f : Published) (j : Fin 2) (k : Fin 255) :
    BitRefValue W (f.producer g j k.val) =
      (match f with | .nullifier => s.nullifier j | .commitment => s.commitmentX j).val.testBit k.val := by
  have h := published size s.encode sat layout checked root active f j ⟨k.val,by omega⟩
  have off : (f.start j+k.val)/8 = (f.start j)/8+k.val/8 := by cases f <;> simp [Published.start] <;> omega
  have bit : (f.start j+k.val)%8 = k.val%8 := by cases f <;> simp [Published.start] <;> omega
  simp only [off,bit,ite_eq_left k.isLt] at h
  rw [fieldByte s f j ⟨k.val/8,by omega⟩] at h
  simp only [le,Vector.getElem_ofFn] at h
  change (BitVec.ofNat 8 ((fieldValue s f j).val >>> (8*(k.val/8)))).getLsbD (k.val%8) = _ at h
  simpa only [fieldValue,BitVec.getLsbD_ofNat,decide_eq_true (show k.val%8 < 8 by omega),
    Bool.true_and,Nat.testBit_shiftRight,Nat.div_add_mod] using h.symm

/-- Read the 255 producer pins of one published coordinate from an extracted assignment. -/
def producerValue {n : Nat} (W : Witness n) (g : RootGroups) (f : Published) (j : Fin 2) : BitVec 255 :=
  Canonical.value (fun k => BitRefValue W (f.producer g j k)) 0

def coordinateIndex (f : Published) (j : Fin 2) : Fin 4 :=
  ⟨match f with | .nullifier => j.val | .commitment => 2+j.val,by cases f <;> simp <;> omega⟩

/-- The bytes actually fed to the verifier encode the entire producer value,
also for adversarial bytes for which statement decoding has yet to succeed. -/
theorem producerBytes {C : ChipCircuit} (size : C.publicWords = 26) (bytes : Bytes 200)
    {W : Witness C.numWords} (sat : C.Satisfies (packFor size bytes) W) {copy : Copies} {g : RootGroups}
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList) (checked : checkPublished C copy g)
    (root : g.root ∈ C.groups.toList) (active : 0 < g.root.invocations) (f : Published) (j : Fin 2) :
    Statement.coordinateBytes bytes (coordinateIndex f j) = le 32 (producerValue W g f j).toNat := by
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have bit := published size bytes sat layout checked root active f j ⟨8*i+b,by omega⟩
  have addr : (f.start j+(8*i+b))/8 = 32*(1+(coordinateIndex f j).val)+i := by
    cases f <;> simp [Published.start,coordinateIndex] <;> omega
  have lane : (f.start j+(8*i+b))%8 = b := by cases f <;> simp [Published.start] <;> omega
  simp only [addr,lane] at bit
  simp only [Statement.coordinateBytes,le,Vector.getElem_ofFn]
  change _ = (BitVec.ofNat 8 ((producerValue W g f j).toNat >>> (8*i))).getLsbD b
  rw [BitVec.getLsbD_ofNat,decide_eq_true hb,Bool.true_and,Nat.testBit_shiftRight,BitVec.testBit_toNat,bit]
  split
  · rename_i low
    rw [producerValue,Canonical.value,PackedAdder.decode_bit _ _ low]
    simp [PackedAdder.consecutive,PackedAdder.parity]
  · exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm

attribute [local irreducible] Statement.coordinateBytes producerValue

set_option maxRecDepth 8192 in
/-- Canonical ranges at the four producer buses suffice to extract the typed
public statement from arbitrary bytes with exactly the published field values. -/
theorem decodedFromProducers {C : ChipCircuit} (size : C.publicWords = 26) (bytes : Bytes 200)
    {W : Witness C.numWords} (sat : C.Satisfies (packFor size bytes) W) {copy : Copies} {g : RootGroups}
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList) (checked : checkPublished C copy g)
    (root : g.root ∈ C.groups.toList) (active : 0 < g.root.invocations)
    (canonical : ∀ f j, (producerValue W g f j).toNat < baseModulus) :
    ∃ s, Statement.decode bytes = some s ∧ s.encode = bytes ∧
      (∀ j, (s.nullifier j).val = (producerValue W g .nullifier j).toNat) ∧
      (∀ j, (s.commitmentX j).val = (producerValue W g .commitment j).toNat) := by
  let coord (f : Published) (j : Fin 2) : Base := ⟨_,canonical f j⟩
  have field := producerBytes size bytes sat layout checked root active
  obtain ⟨s,decoded,same,nf,cm⟩ := Statement.decode_of_coordinates bytes (coord .nullifier)
    (coord .commitment) (field .nullifier) (field .commitment)
  exact ⟨s,decoded,same,fun j => by rw [nf],fun j => by rw [cm]⟩

/-- The byte layout identifies every typed public field uniquely. -/
theorem statement_injective : Function.Injective Statement.encode := by
  intro a b h
  simpa only [Statement.decode_encode, Option.some.injEq] using congrArg Statement.decode h

end Ironwood.R1CS.Circuit.JoinSplit.Public
