import Boundary.Compression.Offer

/-! A field challenge overwrites a prefix of the tape. The prefix
can end midway through a counter. The next CV, the unused suffix and
the non-tag part of a work limb all come from the original answer. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Security FieldStream Ironwood.Verifier.Query
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

variable {n : ℕ}

def Patch (w : Bool) (m : ℕ) (r s : Batch n) (u v : Batch n) :=
  ∀ i : Fin (front w + n*8), if i.val < m then tape w u i = tape w v i
    else tape w u i = tape w r i ∧ tape w v i = tape w s i

theorem continuation {w m} {r s u v : Batch n} (patch : Patch w m r s u v)
    (i : Fin n) (eq : r i.succ = s i.succ) : u i.succ = v i.succ := by
  apply eight.injective
  funext j
  let k : Fin (n*8) := ⟨8*i.val+j.val,by omega⟩
  have loc (z : Batch n) :
      tape w z ⟨front w+k.val,by omega⟩ = eight (z i.succ) j := by
    rw [atTail]
    simp only [k,show (8*i.val+j.val)/8 = i.val by omega,
      show (8*i.val+j.val)%8 = j.val by omega]
    rfl
  have p := patch ⟨front w+k.val,by omega⟩
  simp only [loc] at p
  split at p
  · exact p
  · rw [p.1,p.2,eq]

theorem head {w m} {r s u v : Batch n} (patch : Patch w m r s u v)
    (long : front w ≤ m) (cv : (u 0).1 = (v 0).1)
    (tag : w = true → eight (u 0) 7 = eight (v 0) 7) : u 0 = v 0 := by
  have same (i : Fin (front w)) :
      eight (u 0) ⟨4+i.val,by cases w <;> simp [front] at * <;> omega⟩ =
      eight (v 0) ⟨4+i.val,by cases w <;> simp [front] at * <;> omega⟩ := by
    have p := patch ⟨i.val,by omega⟩
    rw [ite_eq_left (show i.val < m by omega),atHead,atHead] at p
    exact p
  apply Prod.ext cv
  cases w
  · apply headWords.injective
    funext j
    fin_cases j
    · exact same ⟨0,by decide⟩
    · exact same ⟨1,by decide⟩
    · exact same ⟨2,by decide⟩
    · exact same ⟨3,by decide⟩
  · apply initial.injective
    refine Prod.ext (tag rfl) ?_
    funext j
    fin_cases j
    · exact same ⟨0,by decide⟩
    · exact same ⟨1,by decide⟩
    · exact same ⟨2,by decide⟩

theorem tape_patch {w : Bool} {m extra : ℕ} {r s u v : Batch n}
    (size : front w + n*8 = m+extra)
    (low : ∀ i : Fin m, tape w u ⟨i.val,by omega⟩ = tape w v ⟨i.val,by omega⟩)
    (high : ∀ i : Fin extra,
      tape w u ⟨m+i.val,by omega⟩ = tape w r ⟨m+i.val,by omega⟩ ∧
      tape w v ⟨m+i.val,by omega⟩ = tape w s ⟨m+i.val,by omega⟩) :
    Patch w m r s u v := by
  intro i
  split
  · rename_i lt
    exact low ⟨i.val,lt⟩
  · have eq := high ⟨i.val-m,by omega⟩
    simpa only [show m+(i.val-m) = i.val by omega] using eq

def pinSplit : Batch 10 ≃ Entry.Pins × Digest × (Fin 4 → Limb) :=
  Entry.entrySplit.trans {
    toFun := fun (d,p,t) => (p,d,t)
    invFun := fun (p,d,t) => (d,p,t)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def initSplit : Batch 4 ≃ (Fin 32 × Entry.High) × Digest × Fin (2^59) × (Fin 7 → Limb) :=
  Entry.innerSplit.trans {
    toFun := fun (d,(tag,lo),p,t) => ((tag,p),d,lo,t)
    invFun := fun ((tag,p),d,lo,t) => (d,(tag,lo),p,t)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem pin_local : Local pinSplit := by
  intro p r s i eq
  let u := replace pinSplit p r
  let v := replace pinSplit p s
  have out (z : Batch 10) : pinSplit (replace pinSplit p z) = (p,(pinSplit z).2) :=
    pinSplit.apply_symm_apply _
  have low : (fun j : Fin 80 => tape false u ⟨j.val,by omega⟩) =
      (fun j : Fin 80 => tape false v ⟨j.val,by omega⟩) := by
    apply (fields 40).injective
    apply Entry.pins.injective
    exact (congrArg Prod.fst (out r)).trans (congrArg Prod.fst (out s)).symm
  have high (z : Batch 10) :
      (fun j : Fin 4 => tape false (replace pinSplit p z) ⟨80+j.val,by simp [front]; omega⟩) =
      (fun j : Fin 4 => tape false z ⟨80+j.val,by simp [front]; omega⟩) :=
    congrArg (fun y => y.2.2) (out z)
  have patch : Patch false 80 r s u v :=
    tape_patch (extra := 4) rfl (congrFun low)
      (fun j => ⟨congrFun (high r) j,congrFun (high s) j⟩)
  cases i using Fin.cases with
  | zero =>
    have cv (z : Batch 10) : (replace pinSplit p z 0).1 = (z 0).1 :=
      congrArg (fun y => y.2.1) (out z)
    exact head patch (by decide) ((cv r).trans ((congrArg Prod.fst eq).trans (cv s).symm))
      (by intro h; contradiction)
  | succ j => exact continuation patch j eq

theorem init_local : Local initSplit := by
  intro p r s i eq
  let u := replace initSplit p r
  let v := replace initSplit p s
  have out (z : Batch 4) : initSplit (replace initSplit p z) = (p,(initSplit z).2) :=
    initSplit.apply_symm_apply _
  have low : (fun j : Fin 28 => tape true u ⟨j.val,by omega⟩) =
      (fun j : Fin 28 => tape true v ⟨j.val,by omega⟩) := by
    apply (fields 14).injective
    apply Entry.high.injective
    exact (congrArg (fun y => y.1.2) (out r)).trans (congrArg (fun y => y.1.2) (out s)).symm
  have high (z : Batch 4) :
      (fun j : Fin 7 => tape true (replace initSplit p z) ⟨28+j.val,by simp [front]; omega⟩) =
      (fun j : Fin 7 => tape true z ⟨28+j.val,by simp [front]; omega⟩) :=
    congrArg (fun y => y.2.2.2) (out z)
  have patch : Patch true 28 r s u v :=
    tape_patch (extra := 7) rfl (congrFun low)
      (fun j => ⟨congrFun (high r) j,congrFun (high s) j⟩)
  cases i using Fin.cases with
  | zero =>
    have cv (z : Batch 4) : (replace initSplit p z 0).1 = (z 0).1 :=
      congrArg (fun y => y.2.1) (out z)
    apply head patch (by decide) ((cv r).trans ((congrArg Prod.fst eq).trans (cv s).symm))
    intro _
    have tag (z : Batch 4) : Entry.tagSplit (eight (replace initSplit p z 0) 7) =
        (p.1,(Entry.tagSplit (eight (z 0) 7)).2) :=
      congrArg (fun y => (y.1.1,y.2.2.1)) (out z)
    apply Entry.tagSplit.injective
    exact (tag r).trans (by rw [eq]; exact (tag s).symm)
  | succ j => exact continuation patch j eq

end Ironwood.Boundary.Simulator
