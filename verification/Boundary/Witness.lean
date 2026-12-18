import Boundary.Circuit

/-! Converse to the soundness-side bit interpretation. A satisfying
chip witness gives the very same public bits, gates and copy parities
in the binary statement used by honest replay. -/
noncomputable section
namespace Ironwood.Boundary
open R1CS R1CS.Circuit.JoinSplit

variable {C : ChipCircuit} (d : Dimensions C)

def unpackWords {n : ℕ} (w : Witness n) : Flat :=
  fun j => w.bit (j.val/64) (j.val%64)

theorem words_unpack (w : Witness C.numWords) : words d (unpackWords w) = w := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have b : (64*i.val + k)/64 = i.val := by omega
  have r : (64*i.val + k)%64 = k := by omega
  exact (getLsbD_pack64 _ ⟨k,hk⟩).trans (by
    simp only [unpackWords,b,r,Witness.bit,dite_eq_left i.isLt])

theorem statement_of_satisfies (size : C.publicWords = 26) (x : Security.Public)
    (w : Witness C.numWords) (sat : C.Satisfies (Public.packFor size x) w) :
    Ironwood.BinaryR1CS.statement (binary d x) (fun _ => unpackWords w) () (unpackWords w) := by
  have eq (f : PacketRow) (k : Fin 64) :
      (evalPacketRow w f).getLsbD k.val = Ironwood.BinaryR1CS.parity (unpackWords w) (flatten (f k)) := by
    have h := lane d (unpackWords w) f k
    rw [words_unpack] at h
    exact h
  refine ⟨⟨rfl,?_,?_⟩,?_,?_⟩
  · have unit : w.bit 0 0 = true := sat.1.2.2.1
    simpa [unpackWords] using unit
  · intro j le
    change j.val ≤ 26*64-1 at le
    have h : j.val/64 < 26 := by omega
    have k : j.val/64 < C.publicWords := size.symm ▸ h
    have b : j.val/64 < C.numWords := d.words.symm ▸ (by omega : j.val/64 < 2^21)
    have value := sat.1.2.2.2 ⟨j.val/64,k⟩
    change (if z : j.val/64 < C.numWords then w ⟨j.val/64,z⟩ else 0) = _ at value
    rw [dite_eq_left b] at value
    change w.bit _ _ = (Public.pack x).bit (j.val/64) (j.val%64)
    rw [Witness.bit,dite_eq_left b,Witness.bit,dite_eq_left h,value]
    rfl
  · intro k i
    let r := packets d i
    have abc := congrArg (fun z : Word => z.getLsbD k.val) (sat.2.1 r)
    rw [BitVec.getLsbD_and] at abc
    exact (congrArg₂ Bool.and (eq (C.toInstance.a r) k).symm (eq (C.toInstance.b r) k).symm).trans
      (abc.trans (eq (C.toInstance.c r) k))
  · intro k i
    let r := ports d i
    exact (eq (C.toInstance.copy r) k).symm.trans
      ((congrArg (fun z : Word => z.getLsbD k.val) (sat.2.2 r)).trans BitVec.getLsbD_zero)

end Ironwood.Boundary
