import Boundary.Compression.Positions

/-! Position sampling overwrites the tag and the low bits of exactly
64 limbs. Even for a continuation-first access, every other bit is
supplied by that counter's own raw oracle response. -/
noncomputable section
namespace Ironwood.Boundary.PositionSwap
open Ironwood.Verifier.Query Simulator Security
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 3000

variable {b : ℕ} (h : b ≤ 64)
abbrev Candidate (b : ℕ) := Fin (2^b)
abbrev Values (b : ℕ) := Tag × (Fin 64 → Candidate b)
abbrev Rest (b : ℕ) := Digest × Fin (2^46) × (Fin 64 → Fin (2^(64-b))) × (Fin 3 → Limb)

def split : Replies ≃ Values b × Rest b :=
  (reshape.trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (divide 18 (by decide))
      (Equiv.prodCongr ((Equiv.arrowCongr (Equiv.refl (Fin 64)) (mask h)).trans
        (Equiv.arrowProdEquivProdArrow _ (fun _ => Candidate b) (fun _ => Fin (2^(64-b)))))
          (Equiv.refl _))))).trans {
    toFun := fun (d,(t,l),(v,u),r) => ((t,v),d,l,u,r)
    invFun := fun ((t,v),d,l,u,r) => (d,(t,l),(v,u),r)
    left_inv _ := rfl
    right_inv _ := rfl }

theorem data (r : Replies) : (split h r).1 = (tag r,tape h r) := rfl

variable (y : Values b)

theorem patched (r : Replies) :
    split h (replace (split h) y r) = (y,(split h r).2) :=
  (split h).apply_symm_apply _

theorem word (r : Replies) (i : Fin 64) :
    mask h (Verifier.Query.words (replace (split h) y r) i) = (y.2 i,(mask h (Verifier.Query.words r i)).2) :=
  congrArg (fun z => (z.1.2 i,z.2.2.2.1 i)) (patched h y r)

theorem word_eq {r s : Replies} (i : Fin 64) (eq : Verifier.Query.words r i = Verifier.Query.words s i) :
    Verifier.Query.words (replace (split h) y r) i = Verifier.Query.words (replace (split h) y s) i := by
  apply (mask h).injective
  rw [word,word,eq]

theorem suffix (r : Replies) (i : Fin 3) :
    eight (replace (split h) y r 8) ⟨5+i.val,by omega⟩ = eight (r 8) ⟨5+i.val,by omega⟩ := by
  have loc (z : Replies) :
      (reshape z).2.2.2 i = eight (z 8) ⟨5+i.val,by omega⟩ := by
    fin_cases i <;> rfl
  rw [← loc,← loc]
  exact congrArg (fun z => z.2.2.2.2 i) (patched h y r)

theorem local_split : Local (split h) := by
  intro y r s i eq
  cases i using Fin.cases with
  | zero =>
    have cv (z : Replies) : (replace (split h) y z 0).1 = (z 0).1 :=
      congrArg (fun u => u.2.1) (patched h y z)
    have work (z : Replies) : divide 18 (by decide) (eight (replace (split h) y z 0) 7) =
        (y.1,(divide 18 (by decide) (eight (z 0) 7)).2) :=
      congrArg (fun u => (u.1.1,u.2.2.1)) (patched h y z)
    apply Prod.ext ((cv r).trans ((congrArg Prod.fst eq).trans (cv s).symm))
    apply initial.injective
    apply Prod.ext
    · apply (divide 18 (by decide)).injective
      exact (work r).trans (by rw [eq]; exact (work s).symm)
    · funext j
      have loc (z : Replies) : (initial (z 0).2).2 j =
          Verifier.Query.words z ⟨j.val,by omega⟩ := by fin_cases j <;> rfl
      rw [loc,loc]
      exact word_eq h y _ (by rw [immediate r j,immediate s j,eq])
  | succ i =>
    apply eight.injective
    funext j
    by_cases early : i.val*8+j.val < 61
    · let a : Fin 61 := ⟨i.val*8+j.val,early⟩
      have loc (z : Replies) : Verifier.Query.words z ⟨3+a.val,by omega⟩ = eight (z i.succ) j := by
        rw [continued z a]
        simp only [a,show 1+(i.val*8+j.val)/8 = i.val+1 by omega,
          show (i.val*8+j.val)%8 = j.val by omega]
        rfl
      rw [← loc,← loc]
      exact word_eq h y _ (by rw [loc,loc,eq])
    · have last : i.succ = 8 := by apply Fin.ext; simp; omega
      let a : Fin 3 := ⟨j.val-5,by omega⟩
      have pos : j = ⟨5+a.val,by unfold a; omega⟩ := by apply Fin.ext; simp [a]; omega
      rw [last] at eq ⊢
      rw [pos,suffix _ _ _ a,suffix _ _ _ a,eq]

end Ironwood.Boundary.PositionSwap
