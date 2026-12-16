import Proofs.Hash.Blake2b.Ports

/-! From actual 64-bit frame input and return buses, recover one personalized
compression. For the second block the chaining value comes from the preceding
compression's physical output expressions. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2
open PackedAdder HashBased RecoveryJoinSplit.Blake2b

structure Calls where
  chip : ChipDef
  group : ChipGroup
  first : Nat
  record : Record

def flags (last : Bool) : Word := if last then ~~~0 else 0
def wordsBit (v : Vector Word 8) (k : Nat) := v[k/64]!.getLsbD (k%64)

def Calls.cvSource (c : Calls) (b k : Nat) : Refs :=
  if b = 0 then constant (wordsBit personalCV k)
  else returned c.chip c.group c.first (Fin.ofNat 512 k)

def Calls.count (c : Calls) (b : Nat) := min (33+c.record.size) (128*(b+1))

def busRefs (group : ChipGroup) (i first : Nat) (f : Nat → Refs) (k : Nat) : Refs :=
  equation (group.pinRef i (1+64*first+k)) (f k)

def busCheck (C : ChipCircuit) (ix : PortIndex) (g : ChipGroup) (i first width : Nat)
    (f : Nat → Refs) : Bool :=
  (List.range (64*width)).all fun k => bound C ix (g.pinRef i (1+64*first+k)) (f k)

def Calls.checkBlock (c : Calls) (C : ChipCircuit) (ix : PortIndex) (b : Nat) (last : Bool) : Bool :=
  let check := busCheck C ix c.group (c.first+b)
  check 0 8 (c.cvSource b) && check 8 16 (fun k => c.record.src (1024*b+k)) &&
    check 24 1 (fun k => constant ((BitVec.ofNat 64 (c.count b)).getLsbD k)) &&
    check 25 1 (fun k => constant ((flags last).getLsbD k))

private theorem busWord {C : ChipCircuit} {pub : Witness C.publicWords} {w : Witness C.numWords}
    (sat : C.Satisfies pub w) {ix g i first width f} (h : busCheck C ix g i first width f)
    (j : Nat) (hj : j < width) (v : Word) (bits : ∀ k < 64, eval w (f (64*j+k)) = v.getLsbD k) :
    word (g.pinVal w i) (input (first+j)) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have bit := bound_sound sat (List.all_eq_true.mp h (64*j+k) (List.mem_range.mpr (by omega)))
  simp only [word,input,decode_bit _ _ hk,consecutive,parity,Bool.xor_false]
  change g.pinVal w i (1+64*(first+j)+k) = _
  rw [show 1+64*(first+j)+k = 1+64*first+(64*j+k) by omega]
  exact bit.trans (bits k hk)

private theorem wordBounds (j k : Nat) (hk : k < 64) : (64*j+k)/64 = j ∧ (64*j+k)%64 = k := by omega

private theorem control {C : ChipCircuit} {pub : Witness C.publicWords} {w : Witness C.numWords}
    (sat : C.Satisfies pub w) {g i first ix} (v : Word)
    (h : busCheck C ix g i first 1 (fun k => constant (v.getLsbD k))) :
    word (g.pinVal w i) (input first) = v :=
  busWord sat h 0 (by decide) v (fun k _ => by simpa using evalConst sat (v.getLsbD k))

attribute [local irreducible] busCheck check compress Calls.cvSource Record.bytes

theorem blockOutput {C : ChipCircuit} {pub : Witness C.publicWords} {w : Witness C.numWords}
    (sat : C.Satisfies pub w) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (c : Calls) (member : c.group ∈ C.groups.toList) (body : c.group.body = c.chip.body) (checked : check c.chip)
    {ix b} (active : c.first+b < c.group.invocations) (last : Bool) (small : c.count b < 2^64) (h : c.checkBlock C ix b last)
    (v : Vector Word 8) (chain : ∀ k : Fin 512, eval w (c.cvSource b k.val) = wordsBit v k.val)
    (k : Fin 512) : eval w (returned c.chip c.group (c.first+b) k) =
      wordsBit (compress v (block (c.record.bytes w) b) (c.count b) last) k.val := by
  simp only [Calls.checkBlock,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc,hm⟩,ht⟩,hf⟩ := h
  let pins := c.group.pinVal w (c.first+b)
  have cvEq : cv pins = v := by
    apply Vector.ext
    intro j hj
    simp only [cv,Vector.getElem_ofFn]
    refine (show word pins (input j) = word pins (input (0+j)) by rw [Nat.zero_add]).trans ?_
    apply busWord sat hc j hj
    intro t ht
    have sub := chain ⟨64*j+t,by omega⟩
    simpa only [wordsBit,(wordBounds j t ht).1,(wordBounds j t ht).2,getElem!_pos v j hj] using sub
  have msgEq : message pins = block (c.record.bytes w) b := by
    apply Vector.ext
    intro j hj
    simp only [message,block,Vector.getElem_ofFn]
    apply busWord sat hm j hj
    intro t ht
    rw [c.record.src_sound sat,readWordBit _ _ _ ht]
    unfold byteBit
    rw [show (1024*b+(64*j+t))/8 = 128*b+8*j+t/8 by omega,show (1024*b+(64*j+t))%8 = t%8 by omega]
  have countEq := control sat _ ht
  have flagEq := control sat _ hf
  have now := placed sat layout member active body checked last flagEq k
  change _ = wordsBit (compress (cv pins) (message pins) (word pins (input 24)).toNat last) k.val at now
  rw [evalReturned,now,cvEq,msgEq,show word pins (input 24) = _ from countEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

end Ironwood.R1CS.Circuit.RecoveryBlake2
