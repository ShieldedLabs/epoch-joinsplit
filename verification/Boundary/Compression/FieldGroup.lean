import Boundary.Compression.FieldLocal

/-! All field groups, including the one-field trials with a partial
first limb array. The equivalences expose the *unfiltered* draws.
A filtered trial can then move excluded points into a rejection sum. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Ironwood.Inner Security FieldStream Ironwood.Verifier.Query
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

variable {n k extra bits : ℕ}

def divide (bits : ℕ) (fits : bits ≤ 64) : Limb ≃ Fin (2^bits) × Fin (2^(64-bits)) :=
  (finCongr (by rw [← pow_add,Nat.add_sub_of_le fits] : 2^64 = 2^bits * 2^(64-bits))).trans
    finProdFinEquiv.symm

theorem divide_zero (fits : bits ≤ 64) (a : Limb) :
    (divide bits fits a).1.val = 0 ↔ a.val < 2^(64-bits) := by
  change a.val / 2^(64-bits) = 0 ↔ _
  simp [Nat.div_eq_zero_iff]

def takeFields {m : ℕ} (size : m = k*2 + extra) :
    (Fin m → Limb) ≃ (Fin k → GF128) × (Fin extra → Limb) :=
  (Equiv.arrowCongr (finCongr size) (Equiv.refl _)).trans (splitFields k extra)

def untagged (size : 4+n*8 = k*2 + extra) :
    Batch n ≃ (Fin k → GF128) × Digest × (Fin extra → Limb) :=
  ((plain n).trans (Equiv.prodCongr (Equiv.refl _) (takeFields size))).trans {
    toFun := fun (d,p,t) => (p,d,t)
    invFun := fun (p,d,t) => (d,p,t)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def workFields (fits : bits ≤ 64) (size : 3+n*8 = k*2 + extra) :
    Batch n ≃ (Fin (2^bits) × (Fin k → GF128)) × Digest × Fin (2^(64-bits)) × (Fin extra → Limb) :=
  ((tagged n).trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (divide bits fits) (takeFields size)))).trans {
    toFun := fun (d,(t,a),p,b) => ((t,p),d,a,b)
    invFun := fun ((t,p),d,a,b) => (d,(t,a),p,b)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem patch_of_fields {w : Bool} (size : front w + n*8 = k*2 + extra)
    {r s u v : Batch n}
    (lo : (takeFields size (tape w u)).1 = (takeFields size (tape w v)).1)
    (hi : (takeFields size (tape w u)).2 = (takeFields size (tape w r)).2)
    (hj : (takeFields size (tape w v)).2 = (takeFields size (tape w s)).2) :
    Patch w (k*2) r s u v := by
  apply tape_patch size
  · exact congrFun ((fields k).injective lo)
  · exact fun j => ⟨congrFun hi j,congrFun hj j⟩

theorem local_of_patch {w : Bool} {m : ℕ} {r s u v : Batch n}
    (patch : Patch w m r s u v) (cv : (u 0).1 = (v 0).1)
    (tag : w = true → eight (u 0) 7 = eight (v 0) 7) (eq : r 0 = s 0) :
    u 0 = v 0 := by
  have full : Patch w (front w) r s u v ∨ front w ≤ m := by
    by_cases le : front w ≤ m
    · exact Or.inr le
    left
    intro i
    have h := patch i
    split
    · rename_i lt
      split at h
      · exact h
      rw [h.1,h.2]
      have a := atHead w r ⟨i.val,lt⟩
      have b := atHead w s ⟨i.val,lt⟩
      exact a.trans (by rw [eq]; exact b.symm)
    · rw [ite_eq_right (by omega)] at h
      exact h
  exact full.elim (fun p => head p le_rfl cv tag) (fun le => head patch le cv tag)

theorem untagged_local (size : 4+n*8 = k*2 + extra) : Local (untagged size) := by
  intro y r s i eq
  let f := replace (untagged size) y
  have out (z : Batch n) : untagged size (f z) = (y,(untagged size z).2) :=
    (untagged size).apply_symm_apply _
  have p : Patch false (k*2) r s (f r) (f s) := patch_of_fields size
    ((congrArg Prod.fst (out r)).trans (congrArg Prod.fst (out s)).symm)
    (congrArg (fun t => t.2.2) (out r)) (congrArg (fun t => t.2.2) (out s))
  cases i using Fin.cases with
  | zero =>
    have cv (z : Batch n) : (f z 0).1 = (z 0).1 := congrArg (fun t => t.2.1) (out z)
    exact local_of_patch p ((cv r).trans ((congrArg Prod.fst eq).trans (cv s).symm))
      (by intro h; contradiction) eq
  | succ j => exact continuation p j eq

theorem work_local (fits : bits ≤ 64) (size : 3+n*8 = k*2 + extra) :
    Local (workFields fits size) := by
  intro y r s i eq
  let f := replace (workFields fits size) y
  have out (z : Batch n) : workFields fits size (f z) = (y,(workFields fits size z).2) :=
    (workFields fits size).apply_symm_apply _
  have p : Patch true (k*2) r s (f r) (f s) := patch_of_fields size
    ((congrArg (fun t => t.1.2) (out r)).trans (congrArg (fun t => t.1.2) (out s)).symm)
    (congrArg (fun t => t.2.2.2) (out r)) (congrArg (fun t => t.2.2.2) (out s))
  cases i using Fin.cases with
  | zero =>
    have cv (z : Batch n) : (f z 0).1 = (z 0).1 := congrArg (fun t => t.2.1) (out z)
    refine local_of_patch p ((cv r).trans ((congrArg Prod.fst eq).trans (cv s).symm)) ?_ eq
    intro _
    have tag (z : Batch n) : divide bits fits (eight (f z 0) 7) =
        (y.1,(divide bits fits (eight (z 0) 7)).2) :=
      congrArg (fun t => (t.1.1,t.2.2.1)) (out z)
    apply (divide bits fits).injective
    exact (tag r).trans (by rw [eq]; exact (tag s).symm)
  | succ j => exact continuation p j eq

end Ironwood.Boundary.Simulator
