import Proofs.Transaction.Membership.ParentWitness
import Proofs.Transaction.Notes.Encoding

namespace Ironwood.R1CS.Circuit.JoinSplit.Path
open HashBased RecoveryJoinSplit

private theorem firstHalf (x y : Digest) (k : Fin 256) : byteBitAt (x++y) k.val=byteBitAt x k.val := by
  unfold byteBitAt
  rw [Vector.toArray_append,Array.getElem?_append_left (by simp;omega)]

private theorem secondHalf (x y : Digest) (k : Fin 256) : byteBitAt (x++y) (256+k.val)=byteBitAt y k.val := by
  unfold byteBitAt
  rw [Vector.toArray_append,Array.getElem?_append_right (by simp;omega),Vector.size_toArray,
    show (256+k.val)/8-32=k.val/8 by omega,show (256+k.val)%8=k.val%8 by omega]

theorem PackedTreeHash.inputBit {d ctx msg} (h : PackedTreeHash d ctx msg) (k : Fin 512) :
    h.values (257+k.val)=byteBitAt msg k.val := by
  exact (readBit h.values 257 64 _ k.isLt).symm.trans (congrArg (byteBitAt · k.val) h.message)

/-- All payload and return copies for one path. The high bit of each encoded
field is fixed zero. The second interior operand uses the actual affine XOR
of the current node, sibling and selected left operand. -/
structure Connections (path : Nat → Bool) (hash : Fin 33 → Nat → Bool) : Prop where
  oldCmx : ∀ k : Fin 256, hash 0 (257+k.val)=(if k.val<255 then path (1+k.val) else false)
  oldRho : ∀ k : Fin 256, hash 0 (257+(256+k.val))=(if k.val<255 then path (256+k.val) else false)
  first : ∀ (j : Fin 32) (k : Fin 256), hash j.succ (257+k.val)=path (left j.val+k.val)
  second : ∀ (j : Fin 32) (k : Fin 256), hash j.succ (257+(256+k.val))=
    (path (node j.val+k.val) ^^ path (sibling j.val+k.val) ^^ path (left j.val+k.val))
  returned : ∀ (j : Fin 33) (k : Fin 256), hash j (Blake3.Aligned.outputPin k)=path (node j.val+k.val)

structure TreeFrames (b : ChipBody) (d : ChipDef) (cmx : Base) (i : Input) (anchor : Digest) where
  path : Nat → Bool
  children : (j : Fin 33) → PackedTreeHash d (treeContext j) (childMessage cmx i j)
  holds : b.LocalHolds path
  data : PathValues path cmx i anchor
  copies : Connections path (fun j => (children j).values)

private theorem fieldByte (x : Base) (k : Fin 256) : byteBitAt (le 32 x.val) k.val =
    if k.val<255 then x.val.testBit k.val else false := by
  rw [NoteInput.le_bit _ _ (x.isLt.trans (by decide))]
  by_cases lo : k.val<255
  · rw [ite_eq_left lo]
  · rw [ite_eq_right lo,show k.val=255 by omega,Nat.testBit_lt_two_pow (x.isLt.trans (by decide))]

theorem completePath {b : ChipBody} {d : ChipDef} (parent : ParentWriter b) (abi : Blake3.Aligned.checkChip d)
    (writer : Blake3.Aligned.checkWitness d.body) (cmx : Base) (i : Input) (anchor : Digest)
    (member : i.value=0 ∨ membershipRoot cmx i.rho i.position i.siblings=anchor) :
    Nonempty (TreeFrames b d cmx i anchor) := by
  obtain ⟨path,sat,vals⟩ := parentComplete parent cmx i anchor member
  obtain ⟨child,roots,_⟩ := hashFrames abi writer cmx i
  refine ⟨⟨path,child,sat,vals,⟨?_,?_,?_,?_,fun j k => (roots j k).trans (vals.current j k).symm⟩⟩⟩
  · intro k
    have bit := (child 0).inputBit ⟨k.val,by omega⟩
    change (child 0).values (257+k.val)=byteBitAt (le 32 cmx.val ++ le 32 i.rho.val) k.val at bit
    rw [bit,firstHalf _ _ k,fieldByte]
    split
    · exact (vals.cm ⟨k.val,by assumption⟩).symm
    · rfl
  · intro k
    have bit := (child 0).inputBit ⟨256+k.val,by omega⟩
    change (child 0).values (257+(256+k.val))=byteBitAt (le 32 cmx.val ++ le 32 i.rho.val) (256+k.val) at bit
    rw [bit,secondHalf _ _ k,fieldByte]
    split
    · exact (vals.rho ⟨k.val,by assumption⟩).symm
    · rfl
  · intro j k
    have bit := (child j.succ).inputBit ⟨k.val,by omega⟩
    rw [show (child j.succ).values (257+k.val)=_ from bit,vals.selected j k]
    simp only [childMessage,Fin.val_succ,Nat.succ_ne_zero,↓reduceIte,Nat.add_one_sub_one,Fin.ofNat_val_eq_self]
    split <;> exact firstHalf _ _ k
  · intro j k
    have bit := (child j.succ).inputBit ⟨256+k.val,by omega⟩
    have old : path (node j.val+k.val)=byteBitAt (nodesFor cmx i j.val) k.val := vals.current j.castSucc k
    rw [show (child j.succ).values (257+(256+k.val))=_ from bit,old,vals.adjacent j k,vals.selected j k]
    simp only [childMessage,Fin.val_succ,Nat.succ_ne_zero,↓reduceIte,Nat.add_one_sub_one,Fin.ofNat_val_eq_self]
    cases i.position.getLsbD j.val <;> simp only [Bool.false_eq_true,↓reduceIte,secondHalf _ _ k] <;>
      cases byteBitAt (nodesFor cmx i j.val) k.val <;> cases byteBitAt (i.siblings j) k.val <;> rfl

end Ironwood.R1CS.Circuit.JoinSplit.Path
