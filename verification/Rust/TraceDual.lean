import Rust.Galois
import Ironwood.Inner.Dual

/-! The descending synthetic division in Rust writes a pair of
dual basis elements before advancing to the next coefficient. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.SwitchBasis
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.linear
open Ironwood.Inner Ironwood.Inner.Dual DriftLab
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200

private def Written (a : Image) (j : ℕ) :=
  ∀ i : Fin 128, j ≤ i.val % 64 → a.val[i.val]'(by scalar_tac) = gf128TraceBasis.dual i

private theorem put {a b : Image} {k : Usize} (small : k.val < 64)
    (old : Written a (k.val+1)) (t : F128) (data : t = value k.val)
    (write : b.val = (a.val.set k.val (t * (y+x))).set (64+k.val) t) : Written b k.val := by
  let j : Fin 64 := ⟨k.val,small⟩
  intro i le
  simp only [write,List.getElem_set]
  split
  · have eq : i = Fin.natAdd 64 j := by apply Fin.ext; simp only [Fin.val_natAdd,j]; omega
    rw [eq,high]; exact data
  split
  · have eq : i = j.castAdd 64 := by apply Fin.ext; simp only [Fin.val_castAdd,j]; omega
    rw [eq,Dual.low,data]
  exact old i (by omega)

private theorem advance {k : Usize} (small : k.val < 64) (pos : 0 < k.val)
    (t : F128) (data : t = value k.val) :
    t * x + (if k.val = 4 ∨ k.val = 3 ∨ k.val = 1 then Dual.scale else 0) = value (k.val-1) := by
  rw [descend _ (by omega),Nat.sub_add_cancel pos,data]

private theorem loop_eq (init : Image) :
    GaloisTables.trace_dual_loop x y Dual.scale init Dual.scale 64#usize
      ⦃ a => a.val = List.ofFn gf128TraceBasis.dual ⦄ := by
  unfold GaloisTables.trace_dual_loop
  apply loop.spec_decr_nat (fun s => s.2.2.val)
    (fun s => s.2.2.val ≤ 64 ∧ Written s.1 s.2.2.val ∧
      (0 < s.2.2.val → s.2.1 = value (s.2.2.val-1)))
  · rintro ⟨a,t,j⟩ ⟨le,old,data⟩
    dsimp only at le old data
    simp only [GaloisTables.trace_dual_loop.body]
    split
    · rename_i pos
      step as ⟨k,hk⟩
      have small : k.val < 64 := by scalar_tac
      have prev : Written a (k.val+1) := by rw [show k.val+1 = j.val by scalar_tac]; exact old
      have val : t = value k.val := by rw [hk]; exact data (by scalar_tac)
      rw [xor_eq,bind_ok,mul_ok,bind_ok]
      step as ⟨b,hb⟩
      step as ⟨l,hl⟩
      step
      rw [mul_ok,bind_ok]
      have wrote : Written (b.set l t) k.val := by
        apply put small prev t val
        rw [hb,Array.set_val_eq,Array.set_val_eq,hl]
      simp only [xor_eq,bind_ok,index_mut_back_post]
      split_ifs <;> simp only [spec_ok] <;>
        refine ⟨small.le,wrote,?_,by scalar_tac⟩ <;>
        intro positive <;> rw [← advance small positive t val] <;>
        split <;> first | scalar_tac | simp
    · simp only [spec_ok]
      apply List.ext_getElem
      · simp
      intro i hi h
      rw [List.getElem_ofFn]
      exact old ⟨i,by scalar_tac⟩ (by scalar_tac)
  · refine ⟨by dsimp; decide,?_,fun _ => top.symm⟩
    intro i h
    change 64 ≤ i.val % 64 at h
    omega

theorem dual : GaloisTables.trace_dual ⦃ a => a.val = List.ofFn gf128TraceBasis.dual ⦄ := by
  have first : gf128TraceBasis.basis 1 = x := by
    rw [basis_power]
    change gf64Hom (monbijouX64 ^ 1) * monbijouY128 ^ 0 = _
    rw [pow_one,pow_zero,mul_one]; rfl
  have second : gf128TraceBasis.basis 64 = y := by
    rw [basis_power]
    change gf64Hom (monbijouX64 ^ 0) * monbijouY128 ^ 1 = _
    rw [pow_zero,pow_one,map_one,one_mul]; rfl
  unfold GaloisTables.trace_dual
  apply spec_bind (basis 1#usize (by decide))
  rintro _ rfl
  apply spec_bind (basis 64#usize (by decide))
  rintro _ rfl
  erw [first,second,sq_ok]
  simp only [F128.ONE,bind_ok,xor_eq,mul_ok]
  apply spec_bind (inv_eq _)
  rintro _ rfl
  simp only [ite_eq_right Dual.unit,core.option.Option.expect,ofOption,bind_ok,F128.ZERO]
  exact loop_eq _

structure Tables (ft : GaloisTables) : Prop where
  powers : Ready ft.frob_e ft.frob_inv_e
  trace : ft.tau.val = List.ofFn gf128TraceBasis.dual
  sums : ByteTable.Represents ft.tau_byte_tbl gf128TraceBasis.dual

theorem built : GaloisTables.build ⦃ Tables ⦄ := by
  unfold GaloisTables.build
  apply spec_bind dual
  intro tau ht
  apply spec_mono (prepared tau)
  rintro ft ⟨ready,same,valid⟩
  exact ⟨ready,same ▸ ht,ByteTable.represents valid ht⟩

end Ironwood.Verifier.Rust.Native.SwitchBasis
