import Rust.Cursor
import Rust.Arithmetic

/-! The production field loop, including draws straddling counter zero. -/
noncomputable section
namespace Ironwood.Verifier.Rust.FieldTrial
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript.cursor epoch_joinsplit.field.gf128
open Ironwood.Boundary.FieldStream Ironwood.Verifier.Rust.Cursor Ironwood.Commitment
open Ironwood.Boundary
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {m : ℕ} (w : Bool) (z : Batch m) (k : Usize)
  (fit : k.val*2 ≤ front w + m*8)

def output : Fin k.val → F128 :=
  fields k.val (fun i => tape w z ⟨i.val,by exact i.isLt.trans_le fit⟩)

theorem make_eq (i : Fin k.val) (lo hi : U64)
    (l : lo.val = (tape w z ⟨i.val*2,by omega⟩).val)
    (h : hi.val = (tape w z ⟨i.val*2+1,by omega⟩).val) :
    F128.new lo hi = ok (output w z k fit i) := by
  rw [Native.new_eq]
  congr 1
  apply LaneCodec.bits.symm_apply_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append,LaneCodec.bits_value,output,field_limb,field_limb]
  change hi.val <<< 64 ||| lo.val = _ + 2^64 * _
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show lo.val < 2^64 from lo.bv.isLt),Nat.shiftLeft_eq,
    Nat.mul_comm,Nat.add_comm,l,h]
  rfl

variable (f : Channel.Table) (q : Block) (l : List Security.Key)

theorem vector (small : m+1 < 2^64) (c : XofCursor)
    (hq : family c.cv c.block = q) (hz : z = stream f q m)
    (start : Offset w z 0 c) (pos : 0 < c.pos.val) :
    XofCursor.fields (Framing.keyOracle f) c k (trace l q c.next_counter.val) ⦃ o =>
      o.1.val = List.ofFn (output w z k fit) ∧
      Offset w z (k.val*2) o.2.1 ∧ 0 < o.2.1.pos.val ∧
      o.2.1.next_cv = c.next_cv ∧ o.2.2 = trace l q o.2.1.next_counter.val ⦄ := by
  unfold XofCursor.fields XofCursor.fields_loop
  let xs := List.ofFn (output w z k fit)
  apply loop.spec_decr_nat (fun p => k.val - p.2.2.val.length) (fun p =>
    p.2.2.val.length ≤ k.val ∧ p.2.2.val = xs.take p.2.2.val.length ∧
    Offset w z (p.2.2.val.length*2) p.1 ∧ 0 < p.1.pos.val ∧ family p.1.cv p.1.block = q ∧
    p.1.next_cv = c.next_cv ∧ p.2.1 = trace l q p.1.next_counter.val)
  · rintro ⟨cur,src,buf⟩ ⟨le,done,aligned,positive,fam,cv,calls⟩
    dsimp only at le done aligned positive fam cv calls
    subst src
    simp only [XofCursor.fields_loop.body]
    split
    · rename_i lt
      have lt' : buf.val.length < k.val := lt
      have one := read f w small ⟨buf.val.length*2,by omega⟩ cur l
      dsimp only at one
      rw [fam,← hz] at one
      apply WP.spec_bind (one aligned)
      rintro ⟨lo,c1,s1⟩ ⟨hl,a1,_,f1,cv1,e1⟩
      dsimp only at hl a1 f1 cv1 e1
      subst s1
      have two := read f w small ⟨buf.val.length*2+1,by omega⟩ c1 l
      dsimp only at two
      rw [f1,← hz] at two
      apply WP.spec_bind (two a1)
      rintro ⟨hi,c2,s2⟩ ⟨hh,a2,p2,f2,cv2,e2⟩
      dsimp only at hh a2 p2 f2 cv2 e2
      have mk : F128.new lo hi ⦃ t => t = output w z k fit ⟨_,lt'⟩ ⦄ := by
        rw [make_eq w z k fit ⟨_,lt'⟩ _ _ hl hh]; exact (WP.spec_ok _).mpr rfl
      apply WP.spec_bind mk
      rintro _ rfl
      apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ (lt_of_lt_of_le lt' (by clear done; scalar_tac)))
      intro out pushed
      have len : out.val.length = buf.val.length + 1 := by simp only [pushed,List.length_append,List.length_singleton]
      apply (WP.spec_ok _).mpr
      dsimp only
      rw [len,show (buf.val.length+1)*2 = buf.val.length*2+1+1 by omega]
      refine ⟨⟨lt',?_,a2,p2,f2,cv2.trans (cv1.trans cv),e2⟩,by omega⟩
      rw [pushed,List.take_succ_eq_append_getElem (by simpa only [xs,List.length_ofFn] using lt')]
      exact congrArg₂ List.append done (by simp only [xs,List.getElem_ofFn])
    · have eq : buf.val.length = k.val := le.antisymm (le_of_not_gt ‹¬buf.len < k›)
      rw [eq,List.take_of_length_le (by simp only [xs,List.length_ofFn,le_refl])] at done
      rw [eq] at aligned
      exact (WP.spec_ok _).mpr ⟨done,aligned,positive,cv,rfl⟩
  · exact ⟨Nat.zero_le _,rfl,start,pos,hq,rfl,rfl⟩

def count (w : Bool) (k : ℕ) := 1 + (k*2+7-front w)/8

theorem calls {m : ℕ} {w : Bool} {z : Batch m} {k : ℕ} {c : XofCursor}
    (h : Offset w z (k*2) c) (p : 0 < c.pos.val) :
    c.next_counter.val = count w k := by
  obtain ⟨j,_,hc,le,e⟩ := h
  have size : front w ≤ 4 := by cases w <;> decide
  unfold count
  omega

end Ironwood.Verifier.Rust.FieldTrial
