import Spec.Recovery.Orchard
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The optimized Poseidon rounds may store the three field elements in
different coordinates. Check the two changes of basis, the round constants,
and the linear layer over the concrete Pallas base field. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix
abbrev F := ZMod RecoveryJoinSplit.baseModulus
abbrev V := Fin 3 → F
abbrev M := Matrix (Fin 3) (Fin 3) F

structure Basis where
  gamma : F
  a : F
  b : F
  c : F
  d : F
  deriving DecidableEq, Inhabited

def Basis.identity : Basis := ⟨1,1,0,0,1⟩
def Basis.matrix (t : Basis) : M := !![t.gamma,0,0; 0,t.a,t.b; 0,t.c,t.d]
def Basis.after (t : Basis) (full : Bool) : M :=
  if full then 1 else {t with gamma := t.gamma^5}.matrix

theorem identityMatrix : Basis.identity.matrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def sbox (full : Bool) (x : V) : V := fun i => if full || i.val = 0 then (x i)^5 else x i

theorem transformedBox (t : Basis) (full : Bool) (x : V) (ok : full = true → t = .identity) :
    sbox full (t.matrix *ᵥ x) = t.after full *ᵥ sbox full x := by
  cases full with
  | true => simp [ok rfl,identityMatrix,Basis.after]
  | false =>
    funext i
    fin_cases i <;> simp [sbox,Basis.matrix,Basis.after,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mul_pow]

def isFull (i : Fin 64) : Bool := i.val < 4 || i.val ≥ 60
def mds (p : RecoveryJoinSplit.Parameters) : M := fun i j => p.mds i j
def rc (p : RecoveryJoinSplit.Parameters) (i : Fin 64) : V := fun j => p.roundConstant i j
def standard (p : RecoveryJoinSplit.Parameters) (i : Fin 64) (v : V) :=
  mds p *ᵥ sbox (isFull i) (v + rc p i)

def initial (x y : RecoveryJoinSplit.Base) : V := ![x,y,RecoveryJoinSplit.baseFromNat (2^65)]

structure Round where
  enter : M
  add : V
  mix : M
  deriving Inhabited

def Round.eval (a : Round) (i : Fin 64) (v : V) : V := a.mix *ᵥ sbox (isFull i) (a.enter *ᵥ v + a.add)

structure Schedule where
  round : Fin 64 → Round
  boundary : Fin 65 → Basis
  inner : Fin 64 → Basis

def Schedule.checkRound (s : Schedule) (p : RecoveryJoinSplit.Parameters) (i : Fin 64) : Prop :=
  (isFull i = true → s.inner i = .identity) ∧
  (s.round i).enter * (s.boundary i.castSucc).matrix = (s.inner i).matrix ∧
  (s.round i).add = (s.inner i).matrix *ᵥ rc p i ∧
  (s.round i).mix * (s.inner i).after (isFull i) = (s.boundary i.succ).matrix * mds p

instance (s : Schedule) (p : RecoveryJoinSplit.Parameters) (i : Fin 64) : Decidable (s.checkRound p i) := by
  unfold Schedule.checkRound; infer_instance

def Schedule.check (s : Schedule) (p : RecoveryJoinSplit.Parameters) : Bool :=
  decide (s.boundary 0 = .identity ∧ s.boundary (Fin.last 64) = .identity ∧ ∀ i, s.checkRound p i)

theorem round_eq {s : Schedule} {p i} (h : s.checkRound p i) (v : V) :
    (s.round i).eval i ((s.boundary i.castSucc).matrix *ᵥ v) = (s.boundary i.succ).matrix *ᵥ standard p i v := by
  obtain ⟨full,entry,add,mix⟩ := h
  simp only [Round.eval,Matrix.mulVec_mulVec,entry,add,← Matrix.mulVec_add,transformedBox _ _ _ full,
    Matrix.mulVec_mulVec,mix,standard]

/-- Under the checked coordinate identities the optimized sequence is the
ordinary permutation. The intermediate invariant also gives witnesses for the
optimized sequence starting from any canonical pair of input field elements. -/
theorem fold_eq {s : Schedule} {p} (checked : s.check p) (v : V) :
    (List.finRange 64).foldl (fun x i => (s.round i).eval i x) v =
    (List.finRange 64).foldl (fun x i => standard p i x) v := by
  obtain ⟨first,last,rounds⟩ := of_decide_eq_true checked
  have prefixEq (n : Nat) (hn : n ≤ 64) :
      (List.finRange n).foldl (fun x i => (s.round (i.castLE hn)).eval (i.castLE hn) x) v =
      (s.boundary ⟨n,by omega⟩).matrix *ᵥ
        (List.finRange n).foldl (fun x i => standard p (i.castLE hn) x) v := by
    induction n with
    | zero => simp [first,identityMatrix]
    | succ n ih =>
      rw [List.finRange_succ_last]
      simp only [List.foldl_append,List.foldl_map,List.foldl_cons,List.foldl_nil]
      have prev := ih (by omega)
      change (s.round ⟨n,by omega⟩).eval _ _ = _
      rw [show (List.finRange n).foldl (fun x (i : Fin n) => (s.round (i.castSucc.castLE hn)).eval (i.castSucc.castLE hn) x) v = _ from prev]
      exact round_eq (rounds ⟨n,by omega⟩) _
  have h := prefixEq 64 (by decide)
  have endBasis : s.boundary ⟨64,by decide⟩ = .identity := last
  simpa only [Fin.castLE_refl,endBasis,identityMatrix,Matrix.one_mulVec] using h

def vectorVal (v : Vector RecoveryJoinSplit.Base 3) : V := fun i => v.get i

private def referenceRound (p : RecoveryJoinSplit.Parameters) (v : Vector RecoveryJoinSplit.Base 3) (i : Fin 64) :=
  let s := Vector.ofFn fun k : Fin 3 =>
    let t := v.get k + p.roundConstant i k
    if i.val < 4 || i.val ≥ 60 || k.val = 0 then t*t*t*t*t else t
  Vector.ofFn fun j : Fin 3 => p.mds j 0 * s.get 0 + p.mds j 1 * s.get 1 + p.mds j 2 * s.get 2

private theorem standardVec (p : RecoveryJoinSplit.Parameters) (v : Vector RecoveryJoinSplit.Base 3) (i : Fin 64) :
    standard p i (vectorVal v) = vectorVal (referenceRound p v i) := by
  funext j
  simp only [referenceRound,standard,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mds,sbox,isFull,rc,vectorVal,
    Pi.add_apply,Vector.get,Vector.toArray_ofFn,Array.getElem_ofFn,Fin.val_cast,pow_succ,pow_zero,one_mul]
  rfl

theorem spec (p : RecoveryJoinSplit.Parameters) (x y : RecoveryJoinSplit.Base) :
    ((List.finRange 64).foldl (fun v i => standard p i v) (initial x y)) 0 = RecoveryJoinSplit.poseidon p x y := by
  unfold RecoveryJoinSplit.poseidon
  generalize List.finRange 64 = rounds
  change _ = vectorVal (List.foldl _ #v[x,y,RecoveryJoinSplit.baseFromNat (2^65)] rounds) 0
  have h (rs : List (Fin 64)) (v : Vector RecoveryJoinSplit.Base 3) :
      rs.foldl (fun cur i => standard p i cur) (vectorVal v) = vectorVal (rs.foldl (referenceRound p) v) := by
    induction rs generalizing v with
    | nil => rfl
    | cons i rs ih => simpa only [List.foldl_cons,standardVec] using ih _
  have out := congrFun (h rounds #v[x,y,RecoveryJoinSplit.baseFromNat (2^65)]) 0
  have init : vectorVal #v[x,y,RecoveryJoinSplit.baseFromNat (2^65)] = initial x y := by funext i;fin_cases i <;> rfl
  rw [init] at out
  exact out

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
