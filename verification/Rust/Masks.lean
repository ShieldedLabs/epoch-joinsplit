import Rust.MaskOrder

/-! The same mask schedule used for entry into the bridge and for
terminal evaluation is constructed during circuit preparation. -/
noncomputable section
namespace Ironwood.Verifier.Rust.MaskRuns
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.outer.layout
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

structure Prepared (m : MaskSchedule) : Prop where
  width : m.log_word_len.val = 20
  folds : m.total_folds.val = 13
  window : m.minimal_window.val = boundary 13
  size : m.total_masks.val = 2696
  runs : m.runs.val.map describe = schedule

theorem Prepared.iterator {m} (p : Prepared m) :
    m.marked_addresses ⦃ it => walks it addresses ⦄ := by
  unfold MaskSchedule.marked_addresses
  apply (spec_ok _).mpr
  change Walk 0 (m.runs.deref.val.map describe) addresses
  have eq : m.runs.deref.val = m.runs.val := by simp [alloc.vec.Vec.deref]
  rw [eq,p.runs]
  exact ordered

private theorem verify (m : MaskSchedule) (p : Prepared m) :
    (do
      let it ← m.marked_addresses
      let n ← MaskSchedule.build_loop1 0#usize it
      massert (n = m.total_masks)
      ok m) ⦃ Prepared ⦄ := by
  apply spec_bind p.iterator
  intro it h
  apply spec_bind (count h (by rw [addresses,List.length_ofFn]))
  intro n size
  have eq := UScalar.eq_of_val_eq (size.trans p.size.symm)
  simp only [massert,ite_eq_left eq,bind_ok,spec_ok]
  exact p

theorem build : MaskSchedule.build ⦃ Prepared ⦄ := by
  unfold MaskSchedule.build
  simp only [lift,bind_ok]
  generalize he : MaskSchedule.COUNTS.to_slice.len = folds
  have len : folds.val = 13 := by rw [← he]; unfold MaskSchedule.COUNTS; rfl
  step as ⟨space,_⟩
  apply spec_bind (construct folds space len)
  rintro ⟨runs,start,masks⟩ ⟨_,data,lo,num⟩
  dsimp only at data lo num
  have last : outer.WORD_LEN ⦃ n => n.val = 2^20 ⦄ := by
    unfold outer.WORD_LEN outer.WORD_LOG
    exact Native.powerOfTwo 20#usize (by decide)
  apply spec_bind last
  intro n hn
  have lt : start < n := by
    change start.val < n.val
    rw [lo,hn]
    decide +kernel
  simp only [massert,ite_eq_left lt,bind_ok]
  have size := congrArg List.length data
  rw [List.length_map] at size
  have bound := size.trans_le (length_le 13)
  step as ⟨all,ha⟩
  apply verify ⟨outer.WORD_LOG,folds,start,masks,all⟩
  refine ⟨by unfold outer.WORD_LOG; rfl,len,lo,num.trans (by decide +kernel),?_⟩
  change all.val.map describe = schedule
  rw [ha,List.map_append,data,List.map_singleton]
  simp only [describe,hn,len,schedule]

end Ironwood.Verifier.Rust.MaskRuns
