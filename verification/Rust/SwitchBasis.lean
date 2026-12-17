import Rust.WordBasis
import Rust.RoundOrder

/-! Every pass acts on the current images of the word basis, in the
same order as the transcript. The table is overwritten between passes. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.SwitchBasis
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.linear epoch_joinsplit.frobenius.algebra
open Ironwood.Inner DriftLab Frobenius
open ByteTable
set_option maxHeartbeats 900000
set_option maxRecDepth 5400

abbrev LookupTable := ByteTable.Table 16#usize

def Map (tab : LookupTable) (L : F128 →+ F128) :=
  ∀ x, apply_byte_table tab x ⦃ y => y = L x ⦄

theorem fill_map {a : Image} (L : F128 →+ F128)
    (values : a.val = List.ofFn fun j => L (gf128TraceBasis.basis j)) (scratch : LookupTable) :
    fill_byte_table a scratch ⦃ tab => Map tab L ⦄ := by
  unfold fill_byte_table
  apply spec_mono (filled a scratch (by decide))
  intro tab ok x
  have h := represents ok values x
  simp only [Profiles.lookup,Profiles.eval_basis] at h
  exact h

private theorem pass {tab : LookupTable} (k : ℕ) (r : F128)
    (valid : Map tab (phi (width k)).symm.toAddMonoidHom)
    {a : Image} {v : Vec} (input : a.val = List.ofFn v) :
    switch_basis_loop0_loop0 a tab r 0#usize
      ⦃ out => out.val = List.ofFn fun i => Switch.update (width k) r (v i) ⦄ := by
  unfold switch_basis_loop0_loop0
  apply sweep (switch_basis_loop0_loop0.body tab r)
  · intro b i lt eq
    simp only [switch_basis_loop0_loop0.body,ite_eq_left (show i < 128#usize by scalar_tac)]
    step as ⟨x,hx⟩
    apply spec_bind (valid x)
    rintro _ rfl
    rw [mul_ok,bind_ok,xor_eq,bind_ok]
    step as ⟨c,hc⟩
    step as ⟨j,hj⟩
    refine ⟨c,j,rfl,?_,hj⟩
    simp only [input,List.getElem_ofFn] at eq
    rw [hc,Array.set_val_eq,hx,eq]
    rfl
  · intro b i hi
    simp only [switch_basis_loop0_loop0.body,ite_eq_right (show ¬ i < 128#usize by scalar_tac)]

abbrev Powers := Std.Array Image 128#usize
abbrev Challenges := Std.Array F128 7#usize

def Inverse (powers : Powers) :=
  ∀ (i : ℕ) (hi : i < powers.val.length),
    powers.val[i].val = List.ofFn fun j => (phi i).symm (gf128TraceBasis.basis j)

private theorem width_eq (n : ℕ) : width n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [width,ih,pow_succ,Nat.mul_two]

private theorem loop_eq {powers : Powers} (valid : Inverse powers) (rho : Challenges)
    (n : ℕ) (rs : Messages F128 n) (idx : Usize) (left : idx.val + n = 7)
    (coins : rho.val.drop idx.val = Driver.flatten n rs)
    (table : LookupTable) {a : Image} {v : Vec} (input : a.val = List.ofFn v) :
    switch_basis_loop0 powers rho a table idx
      ⦃ out => out.val = List.ofFn fun i => Switch.applyMap n rs (v i) ⦄ := by
  induction n generalizing idx table a v with
  | zero =>
    unfold switch_basis_loop0
    rw [Driver.unroll]
    simp only [switch_basis_loop0.body,ite_eq_right (show ¬ idx < 7#usize by scalar_tac),
      bind_ok,spec_ok]
    exact input
  | succ n ih =>
    have lt : idx.val < rho.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons lt,Driver.flatten] at coins
    obtain ⟨head,tail⟩ := List.cons.inj coins
    unfold switch_basis_loop0
    rw [Driver.unroll]
    simp only [switch_basis_loop0.body,ite_eq_left (show idx < 7#usize by scalar_tac),Aeneas.Std.bind_assoc]
    step as ⟨k,hk⟩
    apply spec_bind (powerOfTwo k (by omega))
    intro w hw
    have wk : w.val = width n := by rw [hw,width_eq,show k.val = n by omega]
    have small : w.val < 128 := by
      rw [hw]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show k.val < 7 by omega)
    step as ⟨p,hp⟩
    have inverse : p.val = List.ofFn fun j => (phi (width n)).symm (gf128TraceBasis.basis j) := by
      rw [hp,valid,wk]
    apply spec_bind (fill_map (phi (width n)).symm.toAddMonoidHom inverse table)
    intro t good
    step as ⟨r,hr⟩
    rw [hr,head]
    apply spec_bind (pass n rs.1 good input)
    intro b hb
    step as ⟨j,hj⟩
    exact ih rs.2 j (by omega) (by rw [hj]; exact tail) t hb

theorem switched (ft : GaloisTables) (rho : Challenges) (rs : Messages F128 7)
    (basis : (ft.frob_e.val[0]'(by scalar_tac)).val = List.ofFn gf128TraceBasis.basis)
    (valid : Inverse ft.frob_inv_e) (coins : rho.val = Driver.flatten 7 rs) :
    switch_basis ft rho ⦃ a => a.val = List.ofFn fun j =>
      Profiles.switch 7 rs (gf128TraceBasis.basis j) ⦄ := by
  unfold switch_basis
  step as ⟨a,ha⟩
  simp only [F128.ZERO,bind_ok,Profiles.switched]
  exact loop_eq valid rho 7 rs 0#usize rfl coins _ (ha ▸ basis)

end Ironwood.Verifier.Rust.Native.SwitchBasis
