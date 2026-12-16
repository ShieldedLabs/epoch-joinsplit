import Proofs.Transaction.Membership.Ports
import Proofs.Arithmetic.Field.Canonical

/-! Extract a 32-level membership opening from each nonzero Recovery input. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Path
open HashBased HashBased.Relations RecoveryJoinSplit
open Epoch.Certified.Action (readBytes byteBit)

def byteBitAt (v : Bytes n) (i : Nat) := (v.toArray[i/8]?.getD 0).toNat.testBit (i%8)

theorem readBit (w : Nat → Bool) (base n k : Nat) (hk : k < 8*n) :
    byteBitAt (readBytes w base n) k = w (base+k) := by
  have bound : k/8 < n := by omega
  have h := byteBit w base n ⟨k/8,bound⟩ ⟨k%8,by omega⟩
  unfold byteBitAt
  rw [Array.getElem?_eq_getElem (by simpa using bound)]
  change (readBytes w base n)[k/8].toNat.testBit (k%8) = _
  change (readBytes w base n)[k/8].toNat.testBit (k%8) = w (base+8*(k/8)+k%8) at h
  simpa only [Nat.add_assoc,Nat.div_add_mod] using h

theorem bytesEq {a b : Bytes n} (bits : ∀ k < 8*n, byteBitAt a k = byteBitAt b k) : a = b := by
  apply Epoch.Certified.DirectHash.bits_injective
  apply congrArg List.ofFn
  funext i
  exact bits i.val i.isLt

private theorem pairMessage {w : Nat → Bool} {a b : Digest}
    (lo : ∀ k : Fin 256, w (257+k.val) = byteBitAt a k.val)
    (hi : ∀ k : Fin 256, w (257+(256+k.val)) = byteBitAt b k.val) :
    messageBytes w = a ++ b := by
  apply bytesEq
  intro k hk
  rw [messageBytes,readBit _ _ _ _ hk]
  by_cases low : k < 256
  · rw [lo ⟨k,low⟩]
    unfold byteBitAt
    rw [Vector.toArray_append,Array.getElem?_append_left (by simp; omega)]
  · have high : k-256 < 256 := by omega
    rw [show k = 256+(k-256) by omega] at ⊢
    rw [hi ⟨k-256,high⟩]
    unfold byteBitAt
    rw [Vector.toArray_append,Array.getElem?_append_right (by simp; omega),Vector.size_toArray]
    rw [show (256+(k-256))/8-32 = (k-256)/8 by omega,
      show (256+(k-256))%8 = (k-256)%8 by omega]

/-- The top bit of the serialized field coordinate is supplied as a constant zero. -/
def coordinate (w : Nat → Bool) (first : Nat) : Digest :=
  readBytes (fun k => if k < 255 then w (first+k) else false) 0 32

private theorem coordinateBit (w : Nat → Bool) (first : Nat) (k : Fin 256) :
    byteBitAt (coordinate w first) k.val = if k.val < 255 then w (first+k.val) else false := by
  simpa [coordinate,k.isLt] using readBit (fun t => if t < 255 then w (first+t) else false)
    0 32 k.val k.isLt

def position (w : Nat → Bool) : BitVec 32 :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 32 => w (direction i.val))).cast (by simp)

private theorem positionBit (w : Nat → Bool) (i : Fin 32) :
    (position w).getLsbD i.val = w (direction i.val) := by
  simp only [position,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

def neighbor (w : Nat → Bool) (i : Fin 32) : Digest := readBytes w (sibling i.val) 32

def climb (w : Nat → Bool) (initial : Digest) :=
  (List.finRange 32).foldl (fun cur i =>
    if (position w).getLsbD i.val then parentHash i.val (neighbor w i) cur else
      parentHash i.val cur (neighbor w i)) initial

private theorem foldTrace {α : Type} (out : Nat → α) (step : α → Fin n → α)
    (each : ∀ i : Fin n, step (out i.val) i = out (i.val+1)) :
    (List.finRange n).foldl step (out 0) = out n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,List.foldl_append,List.foldl_map]
    exact (congrArg (fun a => step a (Fin.last n))
      (ih (fun v i => step v i.castSucc) (fun i => each i.castSucc))).trans (each (Fin.last n))

variable {C : ChipCircuit} {groups : TreeGroups} {side : Nat} {port : PathPortIndex}
variable {pub : Witness C.publicWords} {W : Witness C.numWords}

/-- The returned digest is the hash of the physical payload at this invocation. -/
private theorem nodeHash (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (member : groups.hash ∈ C.groups.toList) (active : ∀ j, hashInvocation side j < groups.hash.invocations)
    (chip : Blake3.Aligned.check groups.hash.body) (constants : ConstantPorts)
    (fixed : ∀ j, checkTreePorts C groups.hash (hashInvocation side j) (treeContext j) constants)
    (ports : checkPorts C groups side port) (j : Fin 33) :
    readBytes (groups.path.pinVal W side) (node j.val) 32 =
      deriveKey (treeContext j) (messageBytes (groups.hash.pinVal W (hashInvocation side j))).toArray := by
  apply bytesEq
  intro k bound
  rw [readBit _ _ _ _ bound]
  exact (digestBit sat ports j ⟨k,bound⟩).trans
    (placedTreeHash layout member (active j) chip (fixed j) sat ⟨k,bound⟩)

/-- Without assuming canonicality of the path arguments, the circuit forces
a full 32-level hash chain over the exact two byte strings in its leaf. -/
theorem checkedMembership (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (pathMember : groups.path ∈ C.groups.toList) (pathActive : side < groups.path.invocations)
    (member : groups.hash ∈ C.groups.toList) (active : ∀ j, hashInvocation side j < groups.hash.invocations)
    (chip : Blake3.Aligned.check groups.hash.body) (constants : ConstantPorts)
    (fixed : ∀ j, checkTreePorts C groups.hash (hashInvocation side j) (treeContext j) constants)
    (ports : checkPorts C groups side port) (swaps : checkSwaps groups.path.body) (guard : checkGuard groups.path.body) :
    let w := groups.path.pinVal W side
    balanceInput w 511 = 0 ∨
      climb w (deriveKey (treeContext 0) (coordinate w 1 ++ coordinate w 256).toArray) =
        readBytes w 575 32 := by
  let w := groups.path.pinVal W side
  let h := fun j => groups.hash.pinVal W (hashInvocation side j)
  have localSat := C.frameHolds_of_checkedPlacement layout sat pathMember pathActive
  obtain zero | anchor := guard_sound localSat sat.1.2.2.1 guard
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [balanceInput_bit _ _ _ hi,zero ⟨i,hi⟩]
    exact (BitVec.getLsbD_zero (w := 64)).symm
  · right
    have hash := nodeHash sat layout member active chip constants fixed ports
    have first : messageBytes (h 0) = coordinate w 1 ++ coordinate w 256 := by
      apply pairMessage
      · intro k
        have bit := leafBit sat ports (⟨k.val,by omega⟩ : Fin 512)
        rw [coordinateBit]
        change h 0 (257+k.val) = _ at bit
        by_cases low : k.val < 255
        · simpa only [low,↓reduceIte] using bit
        · have top : k.val = 255 := by omega
          simpa [top] using bit
      · intro k
        have bit := leafBit sat ports (⟨256+k.val,by omega⟩ : Fin 512)
        rw [coordinateBit]
        change h 0 (257+(256+k.val)) = _ at bit
        by_cases low : k.val < 255 <;>
          simpa only [show ¬256+k.val < 255 by omega,show 256+k.val ≠ 255 by omega,
            show (256+k.val<511) ↔ (k.val<255) by omega,low,↓reduceIte,Nat.add_sub_cancel_left] using bit
    let result := fun j => readBytes w (node j) 32
    have init : result 0 = deriveKey (treeContext 0) (coordinate w 1 ++ coordinate w 256).toArray := by
      exact (hash 0).trans (congrArg (fun m : Bytes 64 => deriveKey (treeContext 0) m.toArray) first)
    change climb w _ = _
    rw [← init]
    have final : result 32 = readBytes w 575 32 := by
      apply bytesEq
      intro k hk
      exact (readBit _ _ _ _ hk).trans ((anchor ⟨k,hk⟩).trans (readBit _ _ _ _ hk).symm)
    refine Eq.trans (foldTrace result _ ?_) final
    intro j
    have args := parentBits sat ports localSat swaps j
    have eq := hash j.succ
    have step (dir : Bool) (hd : w (direction j.val) = dir) :
        messageBytes (h j.succ) =
          (if dir then neighbor w j else result j.val) ++ (if dir then result j.val else neighbor w j) := by
      apply pairMessage <;> intro k
      · have x := (args k).1
        change h j.succ _ = (if w _ then _ else _) at x
        cases dir <;> simp only [hd,↓reduceIte,Bool.false_eq_true] at x ⊢ <;> exact x.trans (readBit _ _ 32 _ k.isLt).symm
      · have x := (args k).2
        change h j.succ _ = (if w _ then _ else _) at x
        cases dir <;> simp only [hd,↓reduceIte,Bool.false_eq_true] at x ⊢ <;> exact x.trans (readBit _ _ 32 _ k.isLt).symm
    rw [positionBit]
    have domain (a b : Digest) : deriveKey (treeContext j.succ) (a ++ b).toArray = parentHash j.val a b := parent_domain j a b
    cases hd : w (direction j.val) <;> rw [step _ hd] at eq <;>
      simpa only [Bool.false_eq_true,↓reduceIte,domain,Fin.val_succ,result,w] using eq.symm

/-- Instantiate the input coordinate encodings with the independent Recovery
relation. Position and siblings are extracted from the satisfying frame. -/
theorem membershipRoot_of_checked {w : Nat → Bool} (cmx rho : Base)
    (cx : coordinate w 1 = le 32 cmx.val) (cr : coordinate w 256 = le 32 rho.val)
    (chain : balanceInput w 511 = 0 ∨
      climb w (deriveKey (treeContext 0) (coordinate w 1 ++ coordinate w 256).toArray) = readBytes w 575 32) :
    balanceInput w 511 = 0 ∨ membershipRoot cmx rho (position w) (neighbor w) = readBytes w 575 32 := by
  simpa only [cx,cr,leaf_domain,climb,membershipRoot] using chain

/-- Anchor bytes as delivered to the verifier after the fixed unit word. -/
def publicAnchor {n : Nat} (pub : Witness n) : Digest :=
  readBytes (fun k => pub.bit (1+k/64) (k%64)) 0 32

private theorem publicAnchorBit (sat : C.Satisfies pub W) (size : 5 ≤ C.publicWords) (k : Fin 256) :
    BitRefValue W (publicBus 0 k.val) = byteBitAt (publicAnchor pub) k.val := by
  rw [publicAnchor,readBit _ _ _ _ k.isLt]
  have pkt : 1+k.val/64 < C.publicWords := by omega
  have legal : 1+k.val/64 < C.numWords := Nat.lt_of_lt_of_le pkt sat.1.2.1
  have word := sat.1.2.2.2 ⟨1+k.val/64,pkt⟩
  change (if h : 1+k.val/64 < C.numWords then W ⟨1+k.val/64,h⟩ else 0#64) = _ at word
  simp only [BitRefValue,publicBus,Nat.zero_add]
  change W.bit (1+k.val/64) (k.val%64) = pub.bit (1+k.val/64) (k.val%64)
  simp only [Witness.bit,legal,pkt,↓reduceDIte]
  rw [dite_eq_left legal] at word
  exact congrArg (fun v : Word => v.getLsbD (k.val%64)) word

/-- Bit order of the 255-bit coordinate which enters a Recovery leaf. -/
theorem coordinateLE (w : Nat → Bool) (start : Nat) :
    coordinate w start = le 32 (Canonical.value w start).toNat := by
  apply bytesEq
  intro k hk
  rw [coordinateBit _ _ ⟨k,hk⟩]
  unfold byteBitAt
  rw [Array.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some,Vector.getElem_toArray,le,Vector.getElem_ofFn]
  change _ = (BitVec.ofNat 8 ((Canonical.value w start).toNat >>> (8*(k/8)))).getLsbD (k%8)
  rw [BitVec.getLsbD_ofNat,decide_eq_true (by omega),Bool.true_and,Nat.testBit_shiftRight,
    Nat.div_add_mod,BitVec.testBit_toNat]
  split
  · rename_i low
    rw [Canonical.value,PackedAdder.decode_bit _ _ low]
    simp [PackedAdder.consecutive,PackedAdder.parity]
  · exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm

attribute [local irreducible] le coordinate Canonical.value

/-- A checked input rho is the canonical Orchard field element whose exact
32 bytes enter the leaf hash. -/
theorem canonicalCoordinate {g : ChipGroup} {i x e s : Nat}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (member : g ∈ C.groups.toList) (active : i < g.invocations)
    (check : Canonical.check g.body e x s baseModulus) :
    ∃ rho : Base, coordinate (g.pinVal W i) x = le 32 rho.val := by
  let rho : Base := ⟨(Canonical.value (g.pinVal W i) x).toNat,
    Canonical.placed layout member active check (by decide) sat⟩
  refine ⟨rho,?_⟩
  dsimp only [rho]
  exact coordinateLE (g.pinVal W i) x

attribute [local irreducible] climb deriveKey publicAnchor readBytes balanceInput
  checkPorts verifyRootFlows checkSwaps checkGuard checkTreePorts

/-- For either input note, an arbitrary satisfying witness binds its returned
cmx, rho and amount to the path verified against the original public anchor. -/
theorem inputMembership {g : RootGroups} {copy : Copies} {hash : ChipGroup}
    (j : Fin 2) (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (size : 5 ≤ C.publicWords) (flows : verifyRootFlows C copy g)
    (pathMember : g.path ∈ C.groups.toList) (pathActive : j.val < g.path.invocations)
    (member : hash ∈ C.groups.toList) (active : ∀ h, hashInvocation j.val h < hash.invocations)
    (chip : Blake3.Aligned.check hash.body) (constants : ConstantPorts)
    (fixed : ∀ h, checkTreePorts C hash (hashInvocation j.val h) (treeContext h) constants)
    (ports : checkPorts C ⟨g.path,hash⟩ j.val port)
    (swaps : checkSwaps g.path.body) (guard : checkGuard g.path.body) :
    let input := g.input.pinVal W j.val
    let path := g.path.pinVal W j.val
    balanceInput input g.pins.inputAmount = 0 ∨
      climb path (deriveKey (treeContext 0)
        (coordinate input g.pins.inputCmx ++ coordinate input g.pins.rho).toArray) = publicAnchor pub := by
  let input := g.input.pinVal W j.val
  let path := g.path.pinVal W j.val
  have amount : balanceInput input g.pins.inputAmount = balanceInput path 511 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [balanceInput_bit _ _ _ hk,balanceInput_bit _ _ _ hk]
    exact verifiedFlow_sound flows sat (.pathAmount j) hk
  have coordinates (first last : Nat) (bus : ∀ k < 255, input (first+k) = path (last+k)) :
      coordinate input first = coordinate path last := by
    apply bytesEq
    intro k hk
    rw [coordinateBit _ _ ⟨k,hk⟩,coordinateBit _ _ ⟨k,hk⟩]
    split
    · exact bus _ (by assumption)
    · rfl
  have cmx := coordinates g.pins.inputCmx 1 (fun _ hk => verifiedFlow_sound flows sat (.pathCommitment j) hk)
  have rho := coordinates g.pins.rho 256 (fun _ hk => verifiedFlow_sound flows sat (.pathRho j) hk)
  have anchor : readBytes path 575 32 = publicAnchor pub := by
    apply bytesEq
    intro k hk
    rw [readBit _ _ _ _ hk]
    exact ((verifiedFlow_sound flows sat (.pathAnchor j) hk).symm.trans (publicAnchorBit sat size ⟨k,hk⟩))
  change balanceInput input _ = _ ∨ climb path _ = _
  rw [amount,cmx,rho,← anchor]
  exact checkedMembership (groups := ⟨g.path,hash⟩) (side := j.val) (port := port) sat layout pathMember pathActive member active chip constants fixed ports swaps guard

/-- Recover the spec's field-valued rho and the opening to the public anchor.
The cmx premise is the bridge supplied by correctness of the note commitment. -/
theorem inputMembershipRoot {g : RootGroups} {copy : Copies} {hash : ChipGroup}
    (j : Fin 2) (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (size : 5 ≤ C.publicWords) (flows : verifyRootFlows C copy g)
    (pathMember : g.path ∈ C.groups.toList) (pathActive : j.val < g.path.invocations)
    (member : hash ∈ C.groups.toList) (active : ∀ h, hashInvocation j.val h < hash.invocations)
    (chip : Blake3.Aligned.check hash.body) (constants : ConstantPorts)
    (fixed : ∀ h, checkTreePorts C hash (hashInvocation j.val h) (treeContext h) constants)
    (ports : checkPorts C ⟨g.path,hash⟩ j.val port)
    (swaps : checkSwaps g.path.body) (guard : checkGuard g.path.body)
    (inputMember : g.input ∈ C.groups.toList) (inputActive : j.val < g.input.invocations)
    {e s : Nat} (canonical : Canonical.check g.input.body e g.pins.rho s baseModulus)
    (cmx : Base) (commitment : coordinate (g.input.pinVal W j.val) g.pins.inputCmx = le 32 cmx.val) :
    ∃ rho : Base, coordinate (g.input.pinVal W j.val) g.pins.rho = le 32 rho.val ∧
      (balanceInput (g.input.pinVal W j.val) g.pins.inputAmount = 0 ∨
       membershipRoot cmx rho (position (g.path.pinVal W j.val)) (neighbor (g.path.pinVal W j.val)) =
         publicAnchor pub) := by
  obtain ⟨rho,encoded⟩ := canonicalCoordinate sat layout inputMember inputActive canonical
  refine ⟨rho,encoded,?_⟩
  have path := inputMembership j sat layout size flows pathMember pathActive member active chip
    constants fixed ports swaps guard
  simpa only [commitment,encoded,leaf_domain,climb,membershipRoot] using path

end Ironwood.R1CS.Circuit.JoinSplit.Path
