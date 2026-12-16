import Rust.EntryCodec

/-! Extracted loops in the inner wire reader. The postconditions include
the returned reader, so the next offset is derived at every step. -/
noncomputable section
namespace Ironwood.Verifier.Rust.EntryCodec
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.codec epoch_joinsplit.field.gf128 epoch_joinsplit.composition.wire
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500

theorem scalar (r : WireReader) (fit : r.pos.val + 16 ≤ r.bytes.val.length) :
    WireReader.read_f128 r ⦃ z =>
      z.1 = .Ok (Fields.field r.bytes.val r.pos.val) ∧
      z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + 16 ⦄ := by
  unfold WireReader.read_f128
  apply WP.spec_bind (take r 16#usize (by omega))
  rintro ⟨res,next⟩ h
  simp only [show (16#usize).val = 16 from rfl,ite_eq_left fit] at h
  obtain ⟨b,rfl,eq,bytes,pos⟩ := h
  step
  rw [z_post]
  step with Fields.field_eq b 0#usize (by rw [eq]; simp; omega)
  have same : Fields.field b.val 0 = Fields.field r.bytes.val r.pos.val := by
    rw [eq]
    have part (j : ℕ) (small : j ≤ 8) :
        Fields.limb ((r.bytes.val.drop r.pos.val).take 16) j =
          Fields.limb r.bytes.val (r.pos.val+j) := by
      have a : (((r.bytes.val.drop r.pos.val).take 16).drop j).take 8 =
          (r.bytes.val.drop (r.pos.val+j)).take 8 := by
        rw [List.drop_take,List.take_take,List.drop_drop,min_eq_left (by omega)]
      unfold Fields.limb
      rw [a]
    rw [Fields.field,part _ (by decide),part _ (by decide)]
    rfl
  simp [z_post,same,bytes,pos]

theorem array (r : WireReader) (n : Usize) (fit : r.pos.val + 16*n.val ≤ r.bytes.val.length) :
    read_array n r ⦃ z =>
      ∃ a, z.1 = .Ok a ∧ a.val = Fields.decode r n.val ∧
        z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + 16*n.val ⦄ := by
  unfold read_array
  apply WP.spec_bind (show F128.ZERO ⦃ z => z = 0 ⦄ from (WP.spec_ok _).mpr rfl)
  rintro _ rfl
  unfold read_array_loop
  apply loop.spec_decr_nat (fun p => n.val - p.2.2.val) (fun p =>
    p.1.bytes = r.bytes ∧ p.2.2.val ≤ n.val ∧
    p.1.pos.val = r.pos.val + 16*p.2.2.val ∧
    ∀ j, j < p.2.2.val → p.2.1.val[j]? = some (Fields.field r.bytes.val (r.pos.val+16*j)))
  · rintro ⟨cur,dst,i⟩ ⟨buf,le,pos,done⟩
    dsimp only at *
    simp only [read_array_loop.body]
    split
    · rename_i lt
      have hi : i.val < n.val := by scalar_tac
      apply WP.spec_bind (scalar cur (by rw [buf]; omega))
      rintro ⟨res,next⟩ ⟨rfl,bytes,stepPos⟩
      dsimp only at bytes stepPos
      step*
      rename_i eq _
      rw [cf_post] at eq
      cases eq
      refine ⟨bytes.trans buf,by omega,by omega,?_,by omega⟩
      intro j hj
      rw [a_post,Array.set_val_eq]
      by_cases h : j = i.val
      · subst j
        rw [List.getElem?_set_self (by simp; omega),buf,pos]
      · rw [List.getElem?_set_ne (by omega)]
        exact done j (by omega)
    · rename_i ge
      have last : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      refine ⟨dst,rfl,?_,buf,by omega⟩
      apply List.ext_getElem
      · simp [Fields.decode]
      intro j hj _
      have eq := done j (by simp at hj; omega)
      rw [List.getElem?_eq_getElem hj] at eq
      simpa [Fields.decode] using eq
  · simp

def nonceAt (xs : List U8) (i : ℕ) :=
  (xs[i]?.getD 0#u8).val + 256 * (xs[i+1]?.getD 0#u8).val

theorem read_two (r : WireReader) (fit : r.pos.val + 2 ≤ r.bytes.val.length) :
    WireReader.read_nonce r 2#usize ⦃ z =>
      ∃ a, z.1 = .Ok a ∧ a.val = nonceAt r.bytes.val r.pos.val ∧
        z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + 2 ⦄ := by
  simp only [nonceAt,List.getElem?_eq_getElem (show r.pos.val < r.bytes.val.length by omega),
    List.getElem?_eq_getElem (show r.pos.val + 1 < r.bytes.val.length by omega),Option.getD_some]
  exact nonce r fit

def nonces (r : WireReader) (n : ℕ) :=
  List.ofFn fun i : Fin n => nonceAt r.bytes.val (r.pos.val + 2*i.val)

theorem frob (r : WireReader) (fit : r.pos.val + 14 ≤ r.bytes.val.length) :
    read_frob_nonces r 2#usize ⦃ z =>
      ∃ a, z.1 = .Ok a ∧ a.val.map UScalar.val = nonces r 7 ∧
        z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + 14 ⦄ := by
  unfold read_frob_nonces read_frob_nonces_loop
  apply loop.spec_decr_nat (fun p => 7 - p.2.2.val) (fun p =>
    p.1.bytes = r.bytes ∧ p.2.2.val ≤ 7 ∧
    p.1.pos.val = r.pos.val + 2*p.2.2.val ∧
    ∀ j, j < p.2.2.val → (p.2.1.val[j]?).map UScalar.val = some (nonceAt r.bytes.val (r.pos.val+2*j)))
  · rintro ⟨cur,dst,i⟩ ⟨buf,le,pos,done⟩
    dsimp only at *
    simp only [read_frob_nonces_loop.body,inner.FROB_ROUNDS]
    split
    · rename_i lt
      have hi : i.val < 7 := by scalar_tac
      apply WP.spec_bind (read_two cur (by rw [buf]; omega))
      rintro ⟨res,next⟩ ⟨x,rfl,valeq,bytes,stepPos⟩
      dsimp only at bytes stepPos
      step*
      rename_i eq _
      rw [cf_post] at eq
      cases eq
      refine ⟨bytes.trans buf,by omega,by omega,?_,by omega⟩
      intro j hj
      rw [a_post,Array.set_val_eq]
      by_cases h : j = i.val
      · subst j
        rw [List.getElem?_set_self (by simp; omega),Option.map_some,valeq,buf,pos]
      · rw [List.getElem?_set_ne (by omega)]
        exact done j (by omega)
    · rename_i ge
      have last : i.val = 7 := by scalar_tac
      simp only [spec_ok]
      refine ⟨dst,rfl,?_,buf,by omega⟩
      apply List.ext_getElem
      · simp [nonces]
      intro j hj _
      simp at hj
      have eq := done j (by omega)
      simp only [nonces,List.getElem_ofFn,List.getElem_map]
      rw [List.getElem?_eq_getElem (show j < dst.val.length by simp; omega)] at eq
      exact Option.some.inj eq
  · simp

theorem round_nonces (r : WireReader) (n : Usize) (fit : r.pos.val + 2*n.val ≤ r.bytes.val.length) :
    read_round_nonces r n 2#usize ⦃ z =>
      ∃ a, z.1 = .Ok a ∧ a.val.map UScalar.val = nonces r n.val ∧
        z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + 2*n.val ⦄ := by
  unfold read_round_nonces read_round_nonces_loop
  apply loop.spec_decr_nat (fun p => n.val - p.2.val.length) (fun p =>
    p.1.bytes = r.bytes ∧ p.2.val.length ≤ n.val ∧
    p.1.pos.val = r.pos.val + 2*p.2.val.length ∧
    p.2.val.map UScalar.val = nonces r p.2.val.length)
  · rintro ⟨cur,dst⟩ ⟨buf,le,pos,done⟩
    dsimp only at *
    simp only [read_round_nonces_loop.body]
    split
    · rename_i lt
      have hi : dst.val.length < n.val := by scalar_tac
      apply WP.spec_bind (read_two cur (by rw [buf]; omega))
      rintro ⟨res,next⟩ ⟨x,rfl,valeq,bytes,stepPos⟩
      dsimp only at bytes stepPos
      step*
      rename_i eq
      rw [cf_post] at eq
      cases eq
      rw [nonces1_post,List.map_append,done,List.length_append,List.length_singleton]
      refine ⟨bytes.trans buf,by omega,by omega,?_,by omega⟩
      unfold nonces
      rw [List.ofFn_succ',List.concat_eq_append,List.map_singleton,valeq,buf,pos]
      rfl
    · rename_i ge
      have last : dst.val.length = n.val := by scalar_tac
      simp only [spec_ok]
      exact ⟨dst,rfl,last ▸ done,buf,by omega⟩
  · simp [nonces,alloc.vec.Vec.with_capacity]

def rounds (r : WireReader) (n : ℕ) := List.ofFn fun i : Fin n =>
  let j := r.pos.val + 32*i.val
  (⟨Fields.field r.bytes.val j,Fields.field r.bytes.val (j+16)⟩ : sumcheck.RoundPoly)

theorem round_fields (r : WireReader) (n : Usize) (fit : r.pos.val + 32*n.val ≤ r.bytes.val.length) :
    read_rounds r n ⦃ z =>
      ∃ a, z.1 = .Ok a ∧ a.val = rounds r n.val ∧
        z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + 32*n.val ⦄ := by
  unfold read_rounds read_rounds_loop
  apply loop.spec_decr_nat (fun p => n.val - p.2.val.length) (fun p =>
    p.1.bytes = r.bytes ∧ p.2.val.length ≤ n.val ∧
    p.1.pos.val = r.pos.val + 32*p.2.val.length ∧
    p.2.val = rounds r p.2.val.length)
  · rintro ⟨cur,dst⟩ ⟨buf,le,pos,done⟩
    dsimp only at *
    simp only [read_rounds_loop.body]
    split
    · rename_i lt
      have hi : dst.val.length < n.val := by clear done; scalar_tac
      apply WP.spec_bind (array cur 2#usize (by rw [buf]; simp; omega))
      rintro ⟨res,next⟩ ⟨x,rfl,valeq,bytes,stepPos⟩
      dsimp only at bytes stepPos
      step*
      rename_i eq _ _
      rw [cf_post] at eq
      cases eq
      change next.pos.val = cur.pos.val + 32 at stepPos
      rw [rounds1_post,List.length_append,List.length_singleton]
      refine ⟨bytes.trans buf,by omega,by omega,?_,by omega⟩
      have one : g1 = Fields.field cur.bytes.val cur.pos.val := by
        rw [g1_post]
        simp only [valeq,Fields.decode,List.getElem_ofFn,Nat.mul_zero,Nat.add_zero]
      have two : g2 = Fields.field cur.bytes.val (cur.pos.val+16) := by
        rw [g2_post]
        simp only [valeq,Fields.decode,List.getElem_ofFn,Nat.mul_one]
      conv => lhs; rw [done]
      unfold rounds
      rw [List.ofFn_succ',List.concat_eq_append,one,two,buf,pos]
      rfl
    · rename_i ge
      have last : dst.val.length = n.val := by clear done; scalar_tac
      simp only [spec_ok]
      exact ⟨dst,rfl,last ▸ done,buf,by omega⟩
  · simp [rounds,alloc.vec.Vec.with_capacity]

end Ironwood.Verifier.Rust.EntryCodec
