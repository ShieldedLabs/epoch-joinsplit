import Rust.PositionTrial
import Rust.Arithmetic
import Boundary.Entry

/-! The production field loop, fed by the same compression callback as
position sampling. The constructor callback is the extracted F128::new. -/
noncomputable section
namespace Ironwood.Verifier.Rust.FieldTrial
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript.cursor epoch_joinsplit.field.gf128
open Ironwood.Boundary.FieldStream Ironwood.Verifier.Rust.Positions Ironwood.Commitment
open Ironwood.Boundary
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def make : core.ops.function.Fn Unit (U64 × U64) F128 :=
  let init := fun (_ : Unit) (p : U64 × U64) => let (lo,hi) := p; F128.new lo hi
  let call : Unit → U64 × U64 → Result (F128 × Unit) := fun (_ : Unit) p => do let x ← init () p; ok (x,())
  ⟨⟨⟨fun _ p => do let (x,_) ← call () p; ok x⟩,call⟩,init⟩

variable {m : ℕ} (w : Bool) (z : Batch m) (k : Usize)
  (fit : k.val*2 ≤ front w + m*8)

def output : Fin k.val → F128 :=
  fields k.val (fun i => tape w z ⟨i.val,by exact i.isLt.trans_le fit⟩)

theorem make_eq (i : Fin k.val) (lo hi : U64)
    (l : lo.val = (tape w z ⟨i.val*2,by omega⟩).val)
    (h : hi.val = (tape w z ⟨i.val*2+1,by omega⟩).val) :
    make.call () (lo,hi) = ok (output w z k fit i) := by
  change F128.new lo hi = _
  rw [Native.new_eq]
  congr 1
  apply LaneCodec.bits.symm_apply_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append,LaneCodec.bits_value,output,field_limb,field_limb]
  change hi.val <<< 64 ||| lo.val = _ + 2^64 * _
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show lo.val < 2^64 from lo.bv.isLt),Nat.shiftLeft_eq,
    Nat.mul_comm,Nat.add_comm,l,h]
  rfl

variable {C : Type} (source : Source C) (state : ℕ → C)

theorem vector (valid : HasBatch source state z) (small : m+1 < 2^64)
    (c : Cursor) (start : Offset w z 0 c) (pos : 0 < c.pos.val) :
    Cursor.read_fields source.raw make c k source.input (state c.next_counter.val) () ⦃ o =>
      o.1.val = List.ofFn (output w z k fit) ∧
      Offset w z (k.val*2) o.2.1 ∧ 0 < o.2.1.pos.val ∧ o.2.2 = state o.2.1.next_counter.val ⦄ := by
  unfold Cursor.read_fields Cursor.read_fields_loop
  let xs := List.ofFn (output w z k fit)
  apply loop.spec_decr_nat (fun p => k.val - p.2.2.val.length) (fun p =>
    p.2.2.val.length ≤ k.val ∧ p.2.2.val = xs.take p.2.2.val.length ∧
    Offset w z (p.2.2.val.length*2) p.1 ∧ 0 < p.1.pos.val ∧ p.2.1 = state p.1.next_counter.val)
  · rintro ⟨cur,src,buf⟩ ⟨le,done,aligned,positive,calls⟩
    dsimp only at le done aligned positive calls
    subst src
    simp only [Cursor.read_fields_loop.body]
    split
    · rename_i lt
      have lt' : buf.val.length < k.val := lt
      apply WP.spec_bind (readBatch source state w z valid small
        ⟨buf.val.length*2,by omega⟩ cur aligned)
      rintro ⟨lo,c1,s1⟩ ⟨hl,⟨a1,_⟩,e1⟩
      dsimp only at hl a1 e1
      subst s1
      apply WP.spec_bind (readBatch source state w z valid small
        ⟨buf.val.length*2+1,by omega⟩ c1 a1)
      rintro ⟨hi,c2,s2⟩ ⟨hh,⟨a2,p2⟩,e2⟩
      dsimp only at hh a2 p2 e2
      have mk : make.call () (lo,hi) ⦃ t => t = output w z k fit ⟨_,lt'⟩ ⦄ := by
        rw [make_eq w z k fit ⟨_,lt'⟩ _ _ hl hh]; exact (WP.spec_ok _).mpr rfl
      apply WP.spec_bind mk
      rintro _ rfl
      apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ (lt_of_lt_of_le lt' (by clear done; scalar_tac)))
      intro out pushed
      have len : out.val.length = buf.val.length + 1 := by simp only [pushed,List.length_append,List.length_singleton]
      apply (WP.spec_ok _).mpr
      dsimp only
      rw [len,show (buf.val.length+1)*2 = buf.val.length*2+1+1 by omega]
      refine ⟨⟨lt',?_,a2,p2,e2⟩,by omega⟩
      rw [pushed,List.take_succ_eq_append_getElem (by simpa only [xs,List.length_ofFn] using lt')]
      exact congrArg₂ List.append done (by simp only [xs,List.getElem_ofFn])
    · have eq : buf.val.length = k.val := le.antisymm (le_of_not_gt ‹¬buf.len < k›)
      rw [eq,List.take_of_length_le (by simp only [xs,List.length_ofFn,le_refl])] at done
      rw [eq] at aligned
      exact (WP.spec_ok _).mpr ⟨done,aligned,positive,rfl⟩
  · exact ⟨Nat.zero_le _,rfl,start,pos,rfl⟩

end Ironwood.Verifier.Rust.FieldTrial
