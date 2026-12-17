import Rust.SwitchBasis

/-! A single pass builds both Galois tables. After k squarings the
current image belongs at k in the forward table and -k modulo 128
in the inverse table. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.SwitchBasis
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.linear epoch_joinsplit.frobenius.algebra
open Ironwood.Inner DriftLab Frobenius
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def power (k : ℕ) (j : Fin 128) := (gf128TraceBasis.basis j) ^ (2^k)

private def index (back : Bool) (i : ℕ) := if back then (128-i)%128 else i

private def Populated (back : Bool) (a : Powers) (n : ℕ) :=
  ∀ i (hi : i < a.val.length), index back i < n →
    a.val[i].val = List.ofFn (power (index back i))

private theorem insert {back : Bool} {a : Powers} {k : ℕ} {image : Image}
    (ok : Populated back a k) (data : image.val = List.ofFn (power k))
    (i : Usize) (hit : ∀ j, j < 128 → (index back j = k ↔ i.val = j)) :
    Populated back (a.set i image) (k+1) := by
  intro j hj le
  have lt : j < 128 := by scalar_tac
  simp only [Array.set_val_eq,List.getElem_set]
  by_cases eq : index back j = k
  · rw [ite_eq_left (by have := (hit j lt).mp eq; omega),eq]
    exact data
  · rw [ite_eq_right (by have := (hit j lt).not.mp eq; omega)]
    exact ok _ _ (by omega)

def Ready (a b : Powers) :=
  (a.val[0]'(by scalar_tac)).val = List.ofFn gf128TraceBasis.basis ∧ Inverse b

private theorem complete {a b : Powers} (ha : Populated false a 128)
    (hb : Populated true b 128) : Ready a b := by
  constructor
  · rw [ha _ _ (by decide)]
    simp [power,index]
  intro i hi
  rw [hb _ _ (Nat.mod_lt _ (by decide))]
  have lt : i < 128 := by scalar_tac
  apply congrArg List.ofFn
  funext j
  rw [inverse_frobenius,Nat.mod_eq_of_lt lt]
  rfl

private theorem tables (a b : Powers) {v : Image} (start : v.val = List.ofFn gf128TraceBasis.basis) :
    GaloisTables.from_dual_loop a b v 0#usize ⦃ p => Ready p.1 p.2 ⦄ := by
  unfold GaloisTables.from_dual_loop
  apply loop.spec_decr_nat (fun s => 128 - s.2.2.2.val)
    (fun s => s.2.2.2.val ≤ 128 ∧ Populated false s.1 s.2.2.2.val ∧
      Populated true s.2.1 s.2.2.2.val ∧ s.2.2.1.val = List.ofFn (power s.2.2.2.val))
  · rintro ⟨u,w,x,k⟩ ⟨le,forward,backward,image⟩
    dsimp only at le forward backward image
    simp only [GaloisTables.from_dual_loop.body]
    split
    · rename_i lt
      have small : k.val < 128 := by scalar_tac
      step as ⟨u',hu⟩
      step as ⟨i,hi⟩
      simp only [lift,bind_ok]
      have mask : (i &&& 127#usize).val = (128-k.val)%128 := by
        rw [UScalar.val_and,hi,show (127#usize).val = 2^7 - 1 by rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      step as ⟨w',hw⟩
      apply spec_bind (square image)
      intro y hy
      step as ⟨j,hj⟩
      rw [hu,hw,hj]
      refine ⟨by omega,insert forward image k ?_,insert backward image _ ?_,?_,by omega⟩
      · intro z _; simp [index,eq_comm]
      · intro z hz; rw [mask]; simp only [index,ite_true]; omega
      · rw [hy]
        apply congrArg List.ofFn
        funext z
        rw [power,power,pow_succ 2 k.val,pow_mul]
    · rw [show k.val = 128 by scalar_tac] at forward backward
      simp only [spec_ok]
      exact complete forward backward
  · refine ⟨by scalar_tac,fun _ _ h => by scalar_tac,fun _ _ h => by scalar_tac,?_⟩
    rw [start]
    apply congrArg List.ofFn
    funext z
    simp [power]

theorem prepared (tau : Image) :
    GaloisTables.from_dual tau ⦃ ft => Ready ft.frob_e ft.frob_inv_e ∧ ft.tau = tau ∧
      ByteTable.Built tau ft.tau_byte_tbl 16 ⦄ := by
  unfold GaloisTables.from_dual build_byte_table fill_byte_table
  simp only [F128.ZERO,bind_ok]
  apply spec_bind (ByteTable.filled tau _ (by decide))
  intro tab ht
  apply spec_bind initial
  intro image init
  apply spec_bind (tables _ _ init)
  rintro ⟨a,b⟩ ready
  exact (spec_ok _).mpr ⟨ready,rfl,ht⟩

theorem common (tau : Image) (rho : Challenges) (rs : Messages F128 7)
    (coins : rho.val = Driver.flatten 7 rs) :
    (do
      let ft ← GaloisTables.from_dual tau
      let a ← switch_basis ft rho
      build_byte_table a) ⦃ t => Map t (Profiles.switch 7 rs) ⦄ := by
  apply spec_bind (prepared tau)
  rintro ft ⟨⟨basis,inv⟩,_⟩
  apply spec_bind (switched ft rho rs basis inv coins)
  exact fun _ values => ByteTable.linear _ values

end Ironwood.Verifier.Rust.Native.SwitchBasis
