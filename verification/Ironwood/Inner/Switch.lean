module
public import Ironwood.Inner.Completeness
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Ironwood.Inner.Switch
open Drift Frobenius Finset
open Drift.Binary (Functional bit)
open scoped Classical

variable {H Q F : Type} [Field F] [Fintype F] [CharP F 2] {N k : ℕ} {O : Q → Type}
  (B : Basis F)

/-- Rust apply_switch_map consumes challenges at strides 64,32,...,1. -/
def update (s : ℕ) (r a : F) := a + r * (phi s).symm a

def applyMap : (k : ℕ) → Messages F k → F → F
  | 0,_,a => a
  | k+1,(r,rs),a => applyMap k rs (update (width k) r a)

/-- The first component propagates an incoming square at the last active
slot. The second component gives the individual square weights. -/
def weights : (k : ℕ) → Messages F k → F × Messages F k
  | 0,_ => (1,())
  | k+1,(r,rs) =>
    let (b,bs) := weights k rs
    (b * (phi (width k - 1)).symm r,(b,bs))

def terms : (k : ℕ) → Messages F k → Messages F k → Messages F k → F
  | 0,_,_,_ => 0
  | k+1,(r,rs),(b,bs),(m,ms) => r*m + b*m^2 + terms k rs bs ms

def target (k : ℕ) (rs ms : Messages F k) (v : F) :=
  v + terms k rs (weights k rs).2 ms

def model (d : Functional H F (N*128)) (k : ℕ) (v carry : F) : State H F N k where
  handle := d.handle
  q j u := ∑ i, B.dual i * (phi j.val).symm (d.coeff (finProdFinEquiv (u,i)))
  c j := (if j.val = 0 then v else 0) + (if j.val+1 = width k then carry else 0)

def next (d : Functional H F (N*128)) (s : ℕ) (r : F) : Functional H F (N*128) :=
  {d with coeff := fun i => update s r (d.coeff i)}

theorem inverse_add (s j : ℕ) (a : F) :
    (phi (s+j)).symm a = (phi j).symm ((phi s).symm a) := by
  apply (phi (s+j)).injective
  rw [RingEquiv.apply_symm_apply,iterateFrobeniusEquiv_add_apply,
    RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]

/-- Includes the final width-two step, where both corrections land at zero. -/
theorem model_step (d : Functional H F (N*128)) (v carry m r : F) :
    advance (model B d (k+1) v carry) m r =
    model B (next d (width k) r) k (v+r*m) ((phi (width k-1)).symm r * carry + m^2) := by
  have pos : 0 < width k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => rw [width]; omega
  unfold Frobenius.advance model
  congr 1
  · funext j u
    simp only [next,Fin.val_castAdd,Fin.val_natAdd,update,map_add,map_mul,inverse_add,
      mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  · funext j
    simp only [Fin.val_castAdd,Fin.val_natAdd,width]
    have a : j.val+1 ≠ width k + width k := by omega
    have b : width k + j.val ≠ 0 := by omega
    have c : width k + j.val + 1 = width k + width k ↔ j.val+1 = width k := by omega
    simp only [a,b,c,↓reduceIte,add_zero,zero_add]
    by_cases last : j.val+1 = width k
    · have e : j.val = width k-1 := by omega
      rw [← e]
      split_ifs <;> first | omega | ring
    · simp only [last,↓reduceIte,mul_zero,add_zero]
      split <;> simp

variable (fixed : H → Binary.Bits (N*128)) (keep : H → Binary.Bits (N*128) → Prop)
  (oracle : Oracle H F N O) (o : ∀ q, O q)

def coins : (k : ℕ) → State H F N k → Messages F k → Messages F k
  | 0,_,_ => ()
  | k+1,x,(m,ms) =>
    let a := Request.mk k x m
    let r := oracle.draw a (o (oracle.key a))
    (r,coins k (advance x m r) ms)

def coeff (d : Functional H F (N*128)) (k : ℕ) (rs : Messages F k) (u : Fin N) :=
  ∑ j, B.dual j * applyMap k rs (d.coeff (finProdFinEquiv (u,j)))

theorem replay (k : ℕ) (d : Functional H F (N*128)) (v carry : F) (ms : Messages F k) :
    let x := model B d k v carry
    let rs := coins oracle o k x ms
    result (run o ((rounds B fixed keep oracle k).reduce x ms)) =
      ⟨d.handle,coeff B d k rs,target k rs ms v + (weights k rs).1 * carry⟩ := by
  induction k generalizing d v carry with
  | zero =>
    change result (model B d 0 v carry) = _
    simp [result,model,target,terms,weights,width]
    rfl
  | succ k ih =>
    obtain ⟨m,ms⟩ := ms
    let x := model B d (k+1) v carry
    let a := Request.mk k x m
    let r := oracle.draw a (o (oracle.key a))
    let y := advance x m r
    simp only [coins]
    change result (run o ((rounds B fixed keep oracle k).reduce y ms)) =
      ⟨d.handle,coeff B d (k+1) (r,coins oracle o k y ms),
        target (k+1) (r,coins oracle o k y ms) (m,ms) v +
          (weights (k+1) (r,coins oracle o k y ms)).1 * carry⟩
    unfold y x
    rw [model_step,ih]
    simp only [next,target,weights,terms]
    congr 1
    ring

theorem switched (d : Functional H F (N*128)) (ms : Messages F 7) :
    let rs := coins oracle o 7 (Frobenius.start B d) ms
    run o ((Frobenius.protocol B fixed keep oracle).reduce d ms) =
      ⟨d.handle,coeff B d 7 rs,target 7 rs ms d.value⟩ := by
  have eq : model B d 7 d.value 0 = Frobenius.start B d := by simp [model,Frobenius.start]
  have h := replay B fixed keep oracle o 7 d d.value 0 ms
  simp only [eq,mul_zero,add_zero] at h
  simp only [Frobenius.protocol,Reduction.repack,Reduction.compose,run_bind,run]
  exact h

end Ironwood.Inner.Switch
