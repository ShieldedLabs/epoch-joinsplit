import Boundary.Compression.Transcript
import Ironwood.Commitment.Layout

/-! Field squeezes use the same table as positions. The tape contains
every limb, including unused suffixes. The reserved work limb never
enters a field, even when the next field crosses a counter boundary. -/
noncomputable section
namespace Ironwood.Boundary.FieldStream
open Drift Ironwood.Security Ironwood.Verifier.Query
open Ironwood.Commitment
open Ironwood.Inner
open scoped Classical BigOperators

abbrev Block := Counters.Block
abbrev Batch (n : ℕ) := Fin (n+1) → Answer

def key (b : Block) (i : ℕ) : Security.Key := (b.1,b.2,BitVec.ofNat 64 i,64,24)
def stream (f : Channel.Table) (b : Block) (n : ℕ) : Batch n := fun i => f (key b i.val)

theorem identity {b c : Block} {i j : ℕ} (hi : i < 2^64) (hj : j < 2^64) :
    key b i = key c j ↔ b = c ∧ i = j := by
  constructor
  · intro h
    have e := congrArg (fun a : Security.Key => a.2.2.1.toNat) h
    simp only [key,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at e
    exact ⟨congrArg Counters.blockOf h,e⟩
  · rintro ⟨rfl,rfl⟩; rfl

def front (work : Bool) := if work then 3 else 4

def tailWords (n : ℕ) : (Fin n → Answer) ≃ (Fin (n*8) → Limb) :=
  ((Equiv.arrowCongr (Equiv.refl _) eight).trans (Equiv.curry _ _ _).symm).trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

def headWords : Digest ≃ (Fin 4 → Limb) where
  toFun x := ![(halves x.1).1,(halves x.1).2,(halves x.2).1,(halves x.2).2]
  invFun z := (halves.symm (z 0,z 1),halves.symm (z 2,z 3))
  left_inv x := by simp
  right_inv z := by funext i; fin_cases i <;> simp

def tape {n : ℕ} (work : Bool) (r : Batch n) : Fin (front work + n*8) → Limb :=
  match work with
  | true => Fin.append (initial (r 0).2).2 (tailWords n fun i => r i.succ)
  | false => Fin.append (headWords (r 0).2) (tailWords n fun i => r i.succ)

theorem atHead {n : ℕ} (w : Bool) (r : Batch n) (i : Fin (front w)) :
    tape w r ⟨i.val,by omega⟩ = eight (r 0) ⟨4+i.val,by cases w <;> simp [front] at * <;> omega⟩ := by
  cases w
  · change Fin 4 at i
    fin_cases i <;> rfl
  · change Fin 3 at i
    fin_cases i <;> rfl

theorem atTail {n : ℕ} (w : Bool) (r : Batch n) (i : Fin (n*8)) :
    tape w r ⟨front w + i.val,by omega⟩ =
      eight (r ⟨i.val/8+1,by omega⟩) ⟨i.val%8,by omega⟩ := by
  cases w <;> unfold tape <;> exact Fin.append_right _ _ _

def fields (k : ℕ) : (Fin (k*2) → Limb) ≃ (Fin k → GF128) :=
  (Equiv.arrowCongr (finProdFinEquiv (m := k) (n := 2)).symm (Equiv.refl _)).trans <|
    (Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) LaneCodec.halves.symm)

theorem field_limb (k : ℕ) (z : Fin (k*2) → Limb) (i : Fin k) (j : Fin 2) :
    LaneCodec.halves (fields k z i) j = z ⟨i.val*2+j.val,by omega⟩ := by
  change LaneCodec.halves (LaneCodec.halves.symm _) j = _
  rw [Equiv.apply_symm_apply]
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

def splitFields (k extra : ℕ) : (Fin (k*2+extra) → Limb) ≃
    (Fin k → GF128) × (Fin extra → Limb) :=
  (join (k*2) extra).symm.trans (Equiv.prodCongr (fields k) (Equiv.refl _))

def plain (n : ℕ) : Batch n ≃ Digest × (Fin (4+n*8) → Limb) :=
  (Fin.consEquiv (fun _ => Answer)).symm.trans <|
    (Equiv.prodAssoc _ _ _).trans <| Equiv.prodCongr (Equiv.refl _) <|
      (Equiv.prodCongr headWords (tailWords n)).trans (join 4 _)

def tagged (n : ℕ) : Batch n ≃ Digest × Limb × (Fin (3+n*8) → Limb) :=
  (Fin.consEquiv (fun _ => Answer)).symm.trans <|
    (Equiv.prodAssoc _ _ _).trans <| Equiv.prodCongr (Equiv.refl _) <|
      (Equiv.prodCongr initial (tailWords n)).trans <| (Equiv.prodAssoc _ _ _).trans <|
        Equiv.prodCongr (Equiv.refl _) (join 3 _)

def rawKey (n : ℕ) (s : Block × Fin (n+1)) := key s.1 s.2.val

theorem inj {n : ℕ} (limit : n < 2^64) : Function.Injective (rawKey n) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ eq
  obtain ⟨rfl,he⟩ := (identity (b := b) (c := c) (i := i.val) (j := j.val)
    (by omega) (by omega)).mp eq
  rw [show i = j from Fin.ext he]

abbrev Other (n : ℕ) := {k : Security.Key // k ∉ Set.range (rawKey n)}

/-- A single partition for the entire run. All non-squeeze keys and
out-of-range counters keep their own full 512-bit answers. -/
def group {n : ℕ} (limit : n < 2^64) :
    Channel.Table ≃ (Block → Batch n) × (Other n → Answer) :=
  let split := (Equiv.sumCongr (Equiv.ofInjective (rawKey n) (inj limit)) (Equiv.refl (Other n))).trans
    (Equiv.sumCompl (· ∈ Set.range (rawKey n)))
  (Equiv.arrowCongr split.symm (Equiv.refl Answer)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
      Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)

theorem grouped {n : ℕ} (h : n < 2^64) (s : Block → Batch n) (r : Other n → Answer)
    (b : Block) : stream ((group h).symm (s,r)) b n = s b :=
  congrArg (fun z => z.1 b) ((group h).apply_symm_apply (s,r))

set_option synthInstance.maxSize 2048
theorem law {X : Type} {n : ℕ} (h : n < 2^64) (p : Algo Raw.O X)
    (pay : Log Raw.O → X → ℝ) :
    p.expect [] pay = 𝔼 s : Block → Batch n, 𝔼 r : Other n → Answer,
      Function.uncurry pay (Drift.Table.play ((group h).symm (s,r)) p []) := by
  rw [Drift.Table.law]
  let f := fun t => Function.uncurry pay (Drift.Table.play t p [])
  refine (Fintype.expect_equiv (group h) f (fun x => f ((group h).symm x)) (by simp)).trans ?_
  rw [← Finset.univ_product_univ,Finset.expect_product]

variable {X : Type}

/-- Read consecutive counters from the original CV and block. -/
def read (b : Block) (i : ℕ) : (m : ℕ) → ((Fin m → Answer) → Game X) → Game X
  | 0, next => next Fin.elim0
  | m+1, next => .ask (key b i) fun a =>
      read b (i+1) m fun rest => next (Fin.cons a rest)

theorem read_cost (b : Block) (i m : ℕ) (next : (Fin m → Answer) → Game X)
    {q : ℕ} (cap : ∀ z, (next z).within q) : (read b i m next).within (m+q) := by
  induction m generalizing i with
  | zero => simpa [read] using cap Fin.elim0
  | succ m ih =>
    rw [read,Nat.succ_add,Game.within]
    intro a
    exact ih _ _ fun r => cap (Fin.cons a r)

variable (f : Channel.Table)

theorem read_eq (b : Block) (i m : ℕ) (next : (Fin m → Answer) → Game X)
    {l : Log Raw.O} (ok : Sampling.Consistent f l) :
    Drift.Table.play f (Raw.program (read b i m next)) l =
      Drift.Table.play f (Raw.program (next fun j => f (key b (i+j.val))))
        (Sampling.trace b f l i m) := by
  induction m generalizing i l with
  | zero =>
    rw [read,Sampling.trace,Subsingleton.elim (Fin.elim0 : Fin 0 → Answer)
      (fun j => f (key b (i+j.val)))]
  | succ m ih =>
    rw [read,Sampling.ask f _ _ _ ok,ih _ _ (Sampling.kept f ok _),Sampling.trace]
    have he : Fin.cons (f (key b i)) (fun j : Fin m => f (key b (i+1+j.val))) =
        (fun j : Fin (m+1) => f (key b (i+j.val))) := by
      funext j
      cases j using Fin.cases with
      | zero => simp
      | succ j => simp only [Fin.cons_succ,Fin.val_succ,show i+1+j.val = i+(j.val+1) by omega]
    rw [he]
    rfl

theorem trace_eq (b : Block) (l : Log Raw.O) (i m : ℕ) :
    Sampling.trace b f l i m = Channel.log f l (Channel.squeezeKeys b (List.range' i m)) := by
  induction m generalizing i l with
  | zero => rfl
  | succ m ih => rw [Sampling.trace,ih,List.range'_succ]; rfl

end Ironwood.Boundary.FieldStream
