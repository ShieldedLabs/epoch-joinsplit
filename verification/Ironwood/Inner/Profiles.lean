module
public import Ironwood.Inner.Switch
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The retained-profile algorithm at the level of field operations.
Structure constants specify tower multiplication in the actual word basis.
This layer is independent of the byte tables and the SIMD kernels. -/
@[expose] public section
noncomputable section
namespace Ironwood.Inner.Profiles
open Drift Frobenius Finset
open Drift.Binary (Functional bit)
open scoped Classical
variable {F H I : Type} [Field F] [Fintype F] [CharP F 2] {N : ℕ} (B : Basis F)

abbrev Vec (F : Type) := Fin 128 → F

def coord (a : F) (i : Fin 128) := bit (F := F) (decide (trace (B.dual i * a) = 1))

theorem expand (a : F) : ∑ i, B.basis i * coord B a i = a := by
  have h := congrFun (pack_unpack B (fun _ : Fin 1 => a)) 0
  simpa only [pack,unpack,Equiv.symm_apply_apply,coord] using h

def switch : (k : ℕ) → Messages F k → F →+ F
  | 0,_ => AddMonoidHom.id _
  | k+1,(r,rs) => (switch k rs).comp
    { toFun := Switch.update (width k) r
      map_zero' := by simp [Switch.update]
      map_add' := by intros; simp only [Switch.update,map_add]; ring }

theorem switched (k : ℕ) (rs : Messages F k) (a : F) :
    switch k rs a = Switch.applyMap k rs a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih rs.2 _

variable (L : F →+ F)

theorem eval_basis (a : F) : ∑ i, coord B a i * L (B.basis i) = L a := by
  conv_rhs => rw [← expand B a,map_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold coord bit
  split <;> simp

def columns (d : Vec F) (b : Fin 128) := ∑ j, B.dual j * coord B (d j) b

def contract (h : Vec F) := ∑ b, h b * L (B.basis b)

theorem direct (d : Vec F) :
    contract B L (columns B d) = ∑ j, B.dual j * L (d j) := by
  simp only [contract,columns,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,eval_basis]

/-- Applying the adjoint of multiplication to the retained profile and
switch basis gives one table lookup per invocation weight. -/
def adjoint (h : Vec F) (a : Fin 128) :=
  ∑ b, h b * L (B.basis a * B.basis b)

def lookup (tab : Vec F) (a : F) := ∑ i, coord B a i * tab i

theorem lookup_adjoint (h : Vec F) (a : F) :
    lookup B (adjoint B L h) a = ∑ b, h b * L (a * B.basis b) := by
  simp only [lookup,adjoint,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  let f : F →+ F := L.comp (AddMonoidHom.mulRight (B.basis b))
  change _ = h b * f a
  rw [← eval_basis B f a,mul_sum]
  exact sum_congr rfl fun i _ => by change _ = h b * (coord B a i * L (B.basis i * B.basis b)); ring

theorem factored (d : Vec F) (a : F) :
    lookup B (adjoint B L (columns B d)) a = ∑ j, B.dual j * L (a * d j) := by
  rw [lookup_adjoint]
  exact direct B (L.comp (AddMonoidHom.mulLeft a)) d

/-- Field extension of the binary multiplication tensor. -/
def towerMul (s h : Vec F) (c : Fin 128) :=
  ∑ i, ∑ j, s i * h j * coord B (B.basis i * B.basis j) c

theorem transpose (s h : Vec F) :
    contract B L (towerMul B s h) = ∑ i, s i * adjoint B L h i := by
  simp only [contract,towerMul,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum,eval_basis,adjoint]

variable [Fintype I]

def subsetSums (alpha W : I → F) (b : Fin 128) := ∑ i, W i * coord B (alpha i) b

theorem retained (alpha W : I → F) (d : Vec F) :
    contract B L (towerMul B (subsetSums B alpha W) (columns B d)) =
      ∑ i, W i * ∑ j, B.dual j * L (alpha i * d j) := by
  rw [transpose]
  simp only [subsetSums,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  exact sum_congr rfl fun i _ => congrArg (W i * ·) (factored B L d (alpha i))

theorem trace_coordinates (d : Functional H F (N*128)) (W : Words F N) (k : Fin 128) :
    contract B (phi k.val).symm.toAddMonoidHom
      (fun b => ∑ u, W u * columns B (fun j => d.coeff (finProdFinEquiv (u,j))) b) =
      ∑ u, (start B d).q k u * W u := by
  simp only [contract,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_sum,mul_comm]
  exact congrArg (· * W u) (direct B (phi k.val).symm.toAddMonoidHom _)

theorem finish (d : Functional H F (N*128)) (rs : Messages F 7) (u : Fin N) :
    contract B (switch 7 rs) (columns B (fun j => d.coeff (finProdFinEquiv (u,j)))) =
      Switch.coeff B d 7 rs u := by
  simp only [direct,switched,Switch.coeff]

end Ironwood.Inner.Profiles
