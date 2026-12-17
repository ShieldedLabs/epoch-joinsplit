import Rust.Public
import Boundary.Circuit

namespace Ironwood.Verifier.Rust.Statement
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.recovery Ironwood.R1CS.Circuit.JoinSplit
set_option maxHeartbeats 1500000

abbrev Input := Aeneas.Std.Array U8 200#usize
abbrev Words := Aeneas.Std.Array U64 26#usize

def bytes (b : Input) : Security.Public :=
  Vector.ofFn fun i => ⟨b.val[i.val]'(by scalar_tac) |>.bv⟩

def Correct (b : Input) (w : Words) (n : Nat) :=
  ∀ j : Fin 26, j.val ≤ n → (w.val[j.val]'(by scalar_tac)).bv = Public.pack (bytes b) j

private theorem fill (b : Input) (w : Words) (h : Correct b w 0) :
    public_words_loop b w 0#usize ⦃ v => Correct b v 25 ⦄ := by
  unfold public_words_loop
  apply loop.spec_decr_nat (fun p => 25 - p.2.val)
    (fun p => p.2.val ≤ 25 ∧ Correct b p.1 p.2.val)
  · rintro ⟨buf,i⟩ ⟨hi,done⟩
    dsimp only at hi done
    simp only [public_words_loop.body]
    split
    · rename_i lt
      step*
      have lt' : i.val < 25 := lt
      refine ⟨by omega,?_,by omega⟩
      intro j hj
      rw [a_post]
      by_cases same : j.val = i4.val
      · have len : s1.val.length = 8 := by change s1.length = 8; omega
        have chunk : (to_slice_mut_back s2).val = s1.val := by
          rw [to_slice_mut_back_post,s2_post,Array.from_slice_val _ _ len]
        simp only [same, Std.Array.set_val_eq, List.getElem_set_self]
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        have off : j.val = 1 + (64*i.val+k)/64 := by omega
        have packed := Public.pack_bit (bytes b) ⟨64*i.val+k,by omega⟩
        simp only [R1CS.Witness.bit,← off,dite_eq_left j.isLt,
          show (64*i.val+k)%64 = k by omega] at packed
        rw [packed,i3_post,BitVec.getLsbD_cast]
        rw [BitVec.getLsbD_eq_getElem (by simp;omega),BitVec.fromLEBytes_getElem]
        simp only [List.getElem_map,chunk,s1_post,
          bytes,Vector.getElem_ofFn,Byte.testBit,BitVec.testBit_toNat]
        rw [List.getElem_slice _ _ _ _ (by scalar_tac)]
        simp only [show (64*i.val+k)/8 = i1.val+k/8 by omega,
          show (64*i.val+k)%8 = k%8 by omega]
        simp only [Std.Array.val_to_slice]
      · simpa [Array.set,List.getElem_set_ne,same,Ne.symm same] using done j (by omega)
    · rename_i ge
      have eq : i.val = 25 := by scalar_tac
      simp only [spec_ok]
      exact eq ▸ done
  · exact ⟨by simp,h⟩

theorem refines (b : Input) : public_words b ⦃ w => Correct b w 25 ⦄ := by
  unfold public_words
  step
  apply fill
  intro j hj
  have zero : j.val = 0 := by omega
  simp [w_post,Std.Array.set_val_eq,zero,Public.pack]

def limbs (w : Words) := w.val.map fun x => UInt64.ofBitVec x.bv

private theorem lane (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x.getLsbD k = decide (((UInt64.ofBitVec x >>> k.toUInt64) &&& 1) = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp [← UInt64.toBitVec_inj, Nat.mod_eq_of_lt hk]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    cases j <;> simp [BitVec.getLsbD_ushiftRight,h]
  · intro h
    simpa [BitVec.getLsbD_ushiftRight] using congrArg (fun z : BitVec 64 => z.getLsbD 0) h

/-- Bits actually consumed by the certified binary circuit in Boundary.Circuit. -/
structure PublicPrefix (I : Composition.Circuit) (statement : List UInt64) : Prop where
  length : I.lastPublic.val + 1 = 13*128
  bits : ∀ j : Fin (Composition.N*128), j.val < 13*128 →
    I.publicBits () j = decide ((((statement[j.val/64]?.getD 0) >>> (j.val % 64).toUInt64) &&& 1) = 1)

theorem publicPrefix {C : R1CS.ChipCircuit} (d : Boundary.Dimensions C) (b : Input) :
    public_words b ⦃ w => PublicPrefix (Boundary.binary d (bytes b)) (limbs w) ⦄ := by
  apply WP.spec_mono (refines b)
  intro w ok
  refine ⟨rfl,?_⟩
  intro j hj
  have hi : j.val / 64 < 26 := by omega
  change (Public.pack (bytes b)).bit _ _ = _
  rw [R1CS.Witness.bit,dite_eq_left hi,← ok _ (by simp;omega)]
  rw [limbs,List.getElem?_map,List.getElem?_eq_getElem (by scalar_tac)]
  exact lane _ (j.val%64) (by omega)

end Ironwood.Verifier.Rust.Statement
