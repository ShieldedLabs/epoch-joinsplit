module
public import Ironwood.Inner.Friendly
public import Ironwood.Inner.Skip
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Drift BinaryR1CS Binary Finset
open scoped Classical

def gf128FriendlyPrefix : Prefix GF128 := ⟨monbijouFriendlyPt,monbijouFriendlyPt_linIndep⟩

def byteBasis : Module.Basis (Fin 8) (ZMod 2) GF8 :=
  gf8PowerBasis.basis.reindex (finCongr (by
    rw [gf8PowerBasis, AdjoinRoot.powerBasis_dim, monbijouPoly8_monic_and_deg.2]))

def low (v : Bits 6) (j : Fin 8) : ZMod 2 :=
  if h : j.val < 6 then (if v ⟨j.val,h⟩ then 1 else 0) else 0

theorem byte_power (i : Fin 8) : byteBasis i = monbijouX8 ^ i.val := by
  rw [byteBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

def laneValue (v : Bits 6) := ∑ j, if v j then byteGenerator ^ j.val else 0

theorem laneValue_eq (v : Bits 6) : laneValue v = gf8Hom (byteBasis.equivFun.symm (low v)) := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  have term (i : Fin 8) : gf8Hom (low v i • byteBasis i) =
      if h : i.val < 6 then (if v ⟨i.val,h⟩ then byteGenerator ^ i.val else 0) else 0 := by
    by_cases h : i.val < 6
    · cases e : v ⟨i.val,h⟩ <;> simp [low,h,e,byte_power,map_pow,embedded_root]
    · simp [low,h]
  simp only [term]
  rw [laneValue]
  simp [Fin.sum_univ_succ]

theorem lane_injective : Function.Injective laneValue := by
  intro x y e
  rw [laneValue_eq,laneValue_eq] at e
  have h := byteBasis.equivFun.symm.injective (gf8Hom.injective e)
  funext i
  have g := congrFun h ⟨i.val,by omega⟩
  simp only [low,i.isLt,↓reduceDIte] at g
  cases hx : x i <;> cases hy : y i <;> simp_all

def gridLane : Fin 64 ↪ GF128 :=
  ⟨fun i => laneValue ((lsbEquiv 6).symm i),lane_injective.comp (lsbEquiv 6).symm.injective⟩

theorem gridZero : gridLane 0 = 0 := by
  have e : (lsbEquiv 6).symm 0 = fun _ => false := by
    apply (lsbEquiv 6).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext ((lsbEquiv_val 6 (fun _ => false)).trans (by simp)).symm
  have h : low (fun _ => false) = 0 := by funext i; simp [low]
  change laneValue ((lsbEquiv 6).symm 0) = 0
  rw [e,laneValue_eq,h,map_zero,map_zero]

theorem gridClosed (i j : Fin 64) : ∃ k, gridLane k = gridLane i + gridLane j := by
  let a := (lsbEquiv 6).symm i
  let b := (lsbEquiv 6).symm j
  let c := fun k => a k ^^ b k
  refine ⟨lsbEquiv 6 c,?_⟩
  have e : low c = low a + low b := by
    funext k
    simp only [low,Pi.add_apply,c]
    by_cases h : k.val < 6
    · simp only [h,↓reduceDIte]
      have xor (x y : Bool) : (if x ^^ y then (1 : ZMod 2) else 0) =
          (if x then 1 else 0) + (if y then 1 else 0) := by cases x <;> cases y <;> decide
      exact xor _ _
    · simp [h]
  change laneValue ((lsbEquiv 6).symm (lsbEquiv 6 c)) = laneValue a + laneValue b
  simp only [laneValue_eq,Equiv.symm_apply_apply,e,map_add]

theorem gridOutside (i : Fin 64) : byteGenerator ^ 6 ≠ gridLane i := by
  have shift : gf8Hom (byteBasis 6) = byteGenerator ^ 6 := by rw [byte_power,map_pow,embedded_root]; rfl
  rw [← shift]
  change gf8Hom (byteBasis 6) ≠ laneValue _
  rw [laneValue_eq]
  intro h
  have g := congrArg (fun x => byteBasis.equivFun x 6) (gf8Hom.injective h)
  change byteBasis.equivFun (byteBasis 6) 6 =
    byteBasis.equivFun (byteBasis.equivFun.symm (low ((lsbEquiv 6).symm i))) 6 at g
  rw [Module.Basis.equivFun_self,LinearEquiv.apply_symm_apply] at g
  simp [low] at g

/-- Points 0..63 use the low six powers in the embedded AES byte.
Point 64 is the missing value. Wire index u names point 65+u. -/
def gf128Grid : Grid GF128 where
  lane := gridLane
  zero := gridZero
  closed := gridClosed
  shift := byteGenerator ^ 6
  outside := gridOutside

/-- The public nodes need only the lane and shift. -/
def skipNodes : LaneSkip.Nodes GF128 :=
  ⟨Grid.samples gridLane (byteGenerator ^ 6),gf128Grid.distinct_samples⟩

theorem word_index {N : ℕ} (u : Fin N) (j : Fin 128) :
    (finProdFinEquiv (u,j)).val = 128 * u.val + j.val := by
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem pack_coordinates {N : ℕ} (w : Bits (N*128)) (u : Fin N) (j : Fin 128) :
    monbijouCoordEquiv (Frobenius.pack gf128TraceBasis w u) j =
      if w (finProdFinEquiv (u,j)) then 1 else 0 := by
  have basis (i : Fin 128) : monbijouCoordEquiv (gf128TraceBasis.basis i) j =
      if j = i then 1 else 0 := by
    change monbijouCoordEquiv (monbijouBasis i) j = _
    simpa only [monbijouCoordEquiv,eq_comm] using monbijouBasis.equivFun_self i j
  have f (i) (b : Bool) :
      monbijouCoordEquiv (gf128TraceBasis.basis i * bit b) j =
      if j = i then (if b then 1 else 0) else 0 := by
    cases b <;> simp [bit,basis]
  simp only [Frobenius.pack,map_sum,Finset.sum_apply,f,sum_ite_eq,mem_univ,ite_true]

variable {H D : Type} {N s t : ℕ}
  (I : Instance H (N*128) (7+s) t) (fixed : H → Bits (N*128)) (later : D → Type)


abbrev inner := protocol gf128FriendlyPrefix I fixed gf128Grid.nodes later gf128TraceBasis

theorem inner_complete (o : ∀ q, Answer (H := H) (N := N) (s := s) (t := t) gf128Grid.nodes later q) :
    Correct o (inner I fixed later) :=
  complete gf128FriendlyPrefix I fixed gf128Grid.nodes later o gf128TraceBasis

theorem inner_knowledge [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)] {Y V M : Type} {accept : Y → Prop}
    (tail : Reduction (O := Answer (H := H) (N := N) (s := s) (t := t) gf128Grid.nodes later)
      (.input (Frobenius.output gf128TraceBasis fixed (publicHolds I)) (Frobenius.Words GF128 N))
      (.output accept V) M)
    (cost : Log (Answer (H := H) (N := N) (s := s) (t := t) gf128Grid.nodes later) → ℝ)
    (hs : Sound tail cost) :
    KnowledgeSound (statement I fixed) ((inner I fixed later).compose tail).verify
      (fun l h m => ((inner I fixed later).compose tail).extract l h m ())
      (fun l => Log.weightedCount (rate gf128Grid.nodes later) l + cost l) :=
  knowledge gf128FriendlyPrefix I fixed gf128Grid.nodes later gf128TraceBasis tail cost hs

end Ironwood.Inner
