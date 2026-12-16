import Proofs.Hash.Blake2b.Hash
import Proofs.Transaction.Membership.Ports

/-! Packed copy equations for Recovery's personalized BLAKE2b calls. A source
may be constant, a caller pin, or an affine digest bit of a preceding compression. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2
open PackedAdder HashBased RecoveryJoinSplit.Blake2b
open Epoch.Certified.Action (readBytes)

abbrev Refs := List BitRef
abbrev PortIndex := Refs → CopyLane
def eval {n} (w : Witness n) : Refs → Bool
  | [] => false
  | r::rs => w.bit r.word r.bit ^^ eval w rs

def constant (x : Bool) : Refs := if x then [⟨0,0⟩] else []
def wire (g : ChipGroup) (i pin : Nat) : Refs := [g.pinRef i pin]
def returned (chip : ChipDef) (g : ChipGroup) (i : Nat) (k : Fin 512) : Refs :=
  (outputBit chip k).map (g.pinRef i)

private theorem evalFold {n} (w : Witness n) (rs : Refs) (acc : Bool) :
    rs.foldl (fun a r => a ^^ w.bit r.word r.bit) acc = (acc ^^ eval w rs) := by
  induction rs generalizing acc with
  | nil => simp [eval]
  | cons r rs ih => simp [eval,ih]

theorem evalConstOfUnit {n} {w : Witness n} (unit : w.bit 0 0=true) (v : Bool) : eval w (constant v) = v := by
  cases v <;> simp [eval,constant]
  exact unit

theorem evalConst {C : ChipCircuit} {pub : Witness C.publicWords} {w : Witness C.numWords}
    (sat : C.Satisfies pub w) (v : Bool) : eval w (constant v) = v :=
  evalConstOfUnit sat.1.2.2.1 v

theorem evalReturned {n} (w : Witness n) (chip : ChipDef) (g : ChipGroup) (i : Nat) (k : Fin 512) :
    eval w (returned chip g i k) = parity (g.pinVal w i) (outputBit chip k) := by
  unfold returned
  generalize outputBit chip k = xs
  induction xs with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,eval,parity,ChipGroup.pinVal,ih]

def equation (target : BitRef) (source : Refs) : Refs := target :: source

def bound (C : ChipCircuit) (idx : PortIndex) (target : BitRef) (source : Refs) : Bool :=
  let xs := equation target source
  JoinSplit.Path.portHolds C (idx xs) xs

theorem bound_sound {C : ChipCircuit} {pub : Witness C.publicWords} {w : Witness C.numWords}
    (sat : C.Satisfies pub w) {idx target source} (h : bound C idx target source) :
    w.bit target.word target.bit = eval w source := by
  have eq := JoinSplit.Path.port_sound sat h
  rw [evalFold] at eq
  simpa [equation,eval] using eq

/-- Named sources of the seed and auxiliary bytes. A field serialized in 32
bytes supplies a zero source for bit 255. -/
structure Record where
  seed : Nat → Refs
  tag : UInt8
  size : Nat
  data : Nat → Refs

def Record.bytes {n} (r : Record) (w : Witness n) : Array UInt8 :=
  (readBytes (fun k => eval w (r.seed k)) 0 32).toArray ++ #[r.tag] ++
    (readBytes (fun k => eval w (r.data k)) 0 r.size).toArray

def Record.src (r : Record) (k : Nat) : Refs :=
  if k < 256 then r.seed k else if k < 264 then constant (r.tag.toNat.testBit (k%8))
  else if k < 264+8*r.size then r.data (k-264) else []

theorem Record.bytes_size {n} (r : Record) (w : Witness n) : (r.bytes w).size = 33+r.size := by
  simp [Record.bytes]

private theorem bytesLane (f : Nat → Bool) (n k : Nat) (h : k < 8*n) :
    byteBit (readBytes f 0 n).toArray k = f k := by
  have hi : k/8 < n := by omega
  have v := Epoch.Certified.Action.byteBit f 0 n ⟨k/8,hi⟩ ⟨k%8,by omega⟩
  unfold byteBit
  rw [Array.getElem?_eq_getElem (by simpa using hi)]
  change (readBytes f 0 n)[k/8].toNat.testBit (k%8) = _
  change (readBytes f 0 n)[k/8].toNat.testBit (k%8) = f (0+8*(k/8)+k%8) at v
  simpa only [Nat.zero_add,Nat.div_add_mod] using v

theorem Record.srcOfUnit {n} {w : Witness n} (unit : w.bit 0 0=true) (r : Record) (k : Nat) : eval w (r.src k) = byteBit (r.bytes w) k := by
  by_cases seed : k < 256
  · have b := bytesLane (fun j => eval w (r.seed j)) 32 k seed
    unfold byteBit at *
    simp only [Record.src,seed,↓reduceIte,Record.bytes,Array.getElem?_append_left
      (by simp;omega : k/8 < ((readBytes (fun j => eval w (r.seed j)) 0 32).toArray ++ #[r.tag]).size),
      Array.getElem?_append_left (by simp;omega : k/8 < (readBytes (fun j => eval w (r.seed j)) 0 32).toArray.size)]
    exact b.symm
  by_cases tag : k < 264
  · have ix : k/8 = 32 := by omega
    simp [Record.src,Record.bytes,seed,tag,evalConstOfUnit unit,byteBit,ix,Array.getElem?_append,Array.getElem_push]
  by_cases data : k < 264+8*r.size
  · have b := bytesLane (fun j => eval w (r.data j)) r.size (k-264) (by omega)
    unfold byteBit at b
    simp only [Record.src,seed,tag,data,↓reduceIte,Record.bytes,byteBit]
    rw [Array.getElem?_append_right (by simp;omega)]
    simpa only [Array.size_append,Vector.size_toArray,show #[r.tag].size = 1 by rfl,Nat.reduceAdd,
      show (k-264)/8 = k/8-33 by omega,show (k-264)%8 = k%8 by omega] using b.symm
  · simp only [Record.src,seed,tag,data,↓reduceIte,eval,byteBit]
    rw [Array.getElem?_eq_none (by rw [r.bytes_size];omega)]
    simp

theorem Record.src_sound {C : ChipCircuit} {pub : Witness C.publicWords} {w : Witness C.numWords}
    (sat : C.Satisfies pub w) (r : Record) (k : Nat) : eval w (r.src k) = byteBit (r.bytes w) k :=
  r.srcOfUnit sat.1.2.2.1 k

end Ironwood.R1CS.Circuit.RecoveryBlake2
