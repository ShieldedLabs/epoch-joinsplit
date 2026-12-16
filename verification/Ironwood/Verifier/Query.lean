module
public import Ironwood.Verifier.Positions
public import Ironwood.Outer.Opening
public import Ironwood.Commitment.History
public import Mathlib.Data.BitVec
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! One RSM2 query nonce. Factor the nine 512-bit compression replies
into the next chaining value, work tag and 64 masked draws. Unused bits
are marginalized. The actual cursor can consume a shorter prefix. -/
@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Query
open DriftLab FiatShamir.Blake3
open scoped BigOperators

abbrev Limb := Fin (2^64)
abbrev Tag := Fin (2^18)
abbrev Stream := Digest × Digest
abbrev Replies := Fin 9 → Stream

def halves : Word ≃ Limb × Limb :=
  (BitVec.equivFin (m := 128)).toEquiv.trans
    ((finProdFinEquiv (m := 2^64) (n := 2^64)).symm.trans (Equiv.prodComm _ _))

theorem low (w : Word) : (halves w).1.val = w.toNat % 2^64 := rfl
theorem high (w : Word) : (halves w).2.val = w.toNat / 2^64 := rfl

-- An entire counter block, least significant limb first.
def eight : Stream ≃ (Fin 8 → Limb) where
  toFun a := ![(halves a.1.1).1,(halves a.1.1).2,(halves a.1.2).1,(halves a.1.2).2,
    (halves a.2.1).1,(halves a.2.1).2,(halves a.2.2).1,(halves a.2.2).2]
  invFun f := ((halves.symm (f 0,f 1),halves.symm (f 2,f 3)),
    (halves.symm (f 4,f 5),halves.symm (f 6,f 7)))
  left_inv a := by simp
  right_inv f := by funext i; fin_cases i <;> simp

-- Counter zero reserves the first half for the next CV and the last limb
-- for the leading-zero test. Exactly three positions fit in between.
def initial : Digest ≃ Limb × (Fin 3 → Limb) where
  toFun a := ((halves a.2).2,![(halves a.1).1,(halves a.1).2,(halves a.2).1])
  invFun z := (halves.symm (z.2 0,z.2 1),halves.symm (z.2 2,z.1))
  left_inv a := by simp
  right_inv z := by
    apply Prod.ext
    · simp
    · funext i; fin_cases i <;> simp

def join (a b : ℕ) : (Fin a → Limb) × (Fin b → Limb) ≃ (Fin (a+b) → Limb) where
  toFun z := Fin.append z.1 z.2
  invFun t := (fun i => t (Fin.castAdd b i), fun j => t (Fin.natAdd a j))
  left_inv z := by simp
  right_inv t := by exact Fin.append_castAdd_natAdd

def tail : (Fin 8 → Stream) ≃ (Fin 64 → Limb) :=
  ((Equiv.arrowCongr (Equiv.refl _) eight).trans (Equiv.curry _ _ _).symm).trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

def reshape : Replies ≃ Digest × Limb × ((Fin 64 → Limb) × (Fin 3 → Limb)) :=
  (Fin.consEquiv (fun _ => Stream)).symm.trans <|
    (Equiv.prodAssoc _ _ _).trans <| Equiv.prodCongr (Equiv.refl _) <|
      (Equiv.prodCongr initial tail).trans <| (Equiv.prodAssoc _ _ _).trans <|
        Equiv.prodCongr (Equiv.refl _) ((join 3 64).trans (join 64 3).symm)

def words (r : Replies) := (reshape r).2.2.1

theorem immediate (r : Replies) (i : Fin 3) :
    words r ⟨i.val,by omega⟩ = eight (r 0) ⟨4+i.val,by omega⟩ := by
  fin_cases i <;> rfl

theorem continued (r : Replies) (i : Fin 61) :
    words r ⟨3+i.val,by omega⟩ =
      eight (r ⟨1+i.val/8,by omega⟩) ⟨i.val%8,by omega⟩ := by
  change Fin.append (initial (r 0).2).2 (tail fun i => r i.succ) (Fin.natAdd 3
    (⟨i.val,by omega⟩ : Fin 64)) = _
  rw [Fin.append_right]
  change eight (r ⟨i.val/8+1,by omega⟩) ⟨i.val%8,by omega⟩ = _
  simp [Nat.add_comm]

def tag (r : Replies) : Tag :=
  ((finProdFinEquiv (m := 2^18) (n := 2^46)).symm (reshape r).2.1).1

theorem work (r : Replies) : tag r = 0 ↔ (eight (r 0) 7).val < 2^46 := by
  rw [Fin.ext_iff]
  change (eight (r 0) 7).val / 2^46 = 0 ↔ _
  simp [Nat.div_eq_zero_iff]

variable {b : ℕ} (h : b ≤ 64)
def mask : Limb ≃ Fin (2^b) × Fin (2^(64-b)) :=
  (finCongr (by rw [← pow_add,Nat.sub_add_cancel h] : 2^64 = 2^(64-b)*2^b)).trans <|
    finProdFinEquiv.symm.trans (Equiv.prodComm _ _)

def tape (r : Replies) : Fin 64 → Fin (2^b) := fun i => (mask h (words r i)).1

theorem masked (r : Replies) (i : Fin 64) :
    (tape h r i).val = (words r i).val % 2^b := rfl

private theorem pair {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {f : A → B} {g : C → D} (first : Uniform f) (second : Uniform g) :
    Uniform (fun z : A × C => (f z.1,g z.2)) := by
  intro pay
  rw [← Finset.univ_product_univ,Finset.expect_product,← Finset.univ_product_univ,
    Finset.expect_product]
  refine Eq.trans ?_ (first fun x => 𝔼 y, pay (x,y))
  apply Finset.expect_congr rfl
  intro x _
  exact second fun y => pay (f x,y)

theorem uniform :
    Uniform (fun r : Replies => ((r 0).1,tag r,tape h r)) := by
  have tagLaw := Uniform.fst.comp
    (Uniform.equiv ((finCongr (by decide : 2^64 = 2^18*2^46)).trans
      (finProdFinEquiv (m := 2^18) (n := 2^46)).symm))
  let e := (Equiv.arrowCongr (Equiv.refl (Fin 64)) (mask h)).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ => Fin (2^b)) (fun _ => Fin (2^(64-b))))
  have tapeLaw := (Uniform.fst.comp (Uniform.equiv e)).comp
    (Uniform.fst (B := Fin 3 → Limb))
  have law := (pair (Uniform.equiv (Equiv.refl Digest)) (pair tagLaw tapeLaw)).comp
    (Uniform.equiv reshape)
  intro pay
  refine Eq.trans ?_ (law pay)
  apply Finset.expect_congr rfl
  intro r _
  apply congrArg pay
  exact Prod.ext rfl (Prod.ext rfl (funext fun i => rfl))


open Positions Finset
variable (k : ℕ)

def draw (r : Replies) : Option (Digest × Finset (Fin (2^b))) :=
  if tag r = 0 then (outcome k (tape h r)).map fun s => ((r 0).1,s) else none

def ideal (cv : Digest) (c : Outer.Link.Sample (Fin (2^b)) k) :=
  if c.1 = 0 then some (cv,univ.map c.2) else none

/-- For a fresh stream, the raw cursor is an ideal draw plus independent
exhaustion. Abort is observable and success commits exactly counter zero's CV. -/
theorem distribution [Nonempty (Fin k ↪ Fin (2^b))]
    (pay : Option (Digest × Finset (Fin (2^b))) → ℝ) :
    let δ := exhaustion (Fin (2^b)) k 64
    (𝔼 r : Replies, pay (draw h k r)) =
      δ * pay none + (1 - δ) * 𝔼 cv, 𝔼 c, pay (ideal k cv c) := by
  let obs := fun (cv : Digest) (z : Tag) (s : Option (Finset (Fin (2^b)))) =>
    pay (if z = 0 then s.map (fun set => (cv,set)) else none)
  refine (uniform h (fun a => obs a.1 a.2.1 (outcome k a.2.2))).trans ?_
  rw [← univ_product_univ,expect_product]
  have move {A : Type} [Fintype A] [Nonempty A] (a b : ℝ) (g : A → ℝ) :
      a + b * (𝔼 x, g x) = 𝔼 x, (a + b*g x) := by
    rw [expect_add_distrib,Fintype.expect_const,mul_expect]
  rw [move]
  apply expect_congr rfl
  intro cv _
  rw [← univ_product_univ,expect_product]
  change _ = _ + _ * 𝔼 c : Tag × (Fin k ↪ Fin (2^b)), pay (ideal k cv c)
  rw [← univ_product_univ,expect_product,move]
  apply expect_congr rfl
  intro z _
  rw [Positions.distribution (k := k) (obs cv z)]
  by_cases hz : z = 0 <;> simp [obs,ideal,hz]

end Ironwood.Verifier.Query
