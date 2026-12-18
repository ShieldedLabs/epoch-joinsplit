import Rust.ByteLookup
import Rust.PublicPairs
import Ironwood.Inner.Profiles

/-! Native bit numbers are coordinates in the trace basis.
This gives one interpretation of the Rust byte tables for both
the common switch map and the adjoint tables. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.ByteTable
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.linear
open Ironwood.Commitment Ironwood.Inner Drift
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

theorem coord (x : F128) (j : Fin 128) :
    Profiles.coord gf128TraceBasis x j = Drift.Binary.bit ((LaneCodec.bits x).getLsbD j.val) := by
  let w : Binary.Bits (1*128) := fun i => (LaneCodec.bits x).getLsbD (finProdFinEquiv.symm i).2.val
  have packedWord : Frobenius.pack gf128TraceBasis w 0 = x := by
    have p := Statement.pack_pair (lowLimb x) (highLimb x)
    rw [packed,Equiv.symm_apply_apply] at p
    simpa only [Frobenius.pack,w,Equiv.symm_apply_apply] using p.symm
  have unpack := congrFun (Frobenius.unpack_pack gf128TraceBasis w) (finProdFinEquiv (0,j))
  simp only [Frobenius.unpack,Equiv.symm_apply_apply,packedWord] at unpack
  simpa only [Profiles.coord,w,Equiv.symm_apply_apply] using congrArg (Drift.Binary.bit (F := F128)) unpack

abbrev Basis := Std.Array F128 128#usize

def Represents (tab : Table 16#usize) (v : Profiles.Vec F128) :=
  ∀ x, apply_byte_table tab x ⦃ y => y = Profiles.lookup gf128TraceBasis v x ⦄

theorem represents {a : Basis} {tab : Table 16#usize} (valid : Built a tab 16)
    {v : Profiles.Vec F128} (values : a.val = List.ofFn v) :
    Represents tab v := by
  intro x
  have eq : selected (lookup a.val) 128 (LaneCodec.bits x).toNat =
      Profiles.lookup gf128TraceBasis v x := by
    rw [selected,← Fin.sum_univ_eq_sum_range,Profiles.lookup]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coord,BitVec.testBit_toNat]
    rw [lookup,values,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using j.isLt),List.getElem_ofFn]
    simp [Drift.Binary.bit,ite_mul]
  rw [← eq]
  exact read128 valid x

theorem build {a : Basis} {v : Profiles.Vec F128} (values : a.val = List.ofFn v) :
    build_byte_table a ⦃ tab => Represents tab v ⦄ := by
  unfold build_byte_table fill_byte_table
  simp only [F128.ZERO,bind_ok]
  apply spec_mono (filled a _ (by decide))
  intro tab ok
  exact represents ok values

theorem linear {a : Basis} (L : F128 →+ F128)
    (values : a.val = List.ofFn fun j => L (gf128TraceBasis.basis j)) :
    build_byte_table a ⦃ tab => ∀ x, apply_byte_table tab x ⦃ y => y = L x ⦄ ⦄ := by
  apply spec_mono (build values)
  intro tab ok x
  specialize ok x
  simp only [Profiles.lookup,Profiles.eval_basis] at ok
  exact ok

end Ironwood.Verifier.Rust.Native.ByteTable
