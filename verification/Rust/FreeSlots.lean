import Rust.Addresses

/-! For every occupancy bitmap, a successful preparation returns
addresses inside the original word. No properties of the allocator
or the relative order of the frame groups are needed. -/
noncomputable section
namespace Ironwood.Verifier.Rust.PadSum
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.composition.layout
open Draw (bind_eq_ok post)
set_option maxHeartbeats 850000
set_option maxRecDepth 6000

private theorem next_bound {s : Slice U64} {i n a j : Usize}
    (run : FreeSlots.next_loop s i n = ok (.Ok a,j)) : a < n := by
  unfold FreeSlots.next_loop loop at run
  simp only [FreeSlots.next_loop.body] at run
  split at run
  · rename_i lt
    obtain ⟨flow,step,tail⟩ := bind_eq_ok run
    obtain ⟨k,inc,step⟩ := bind_eq_ok step
    obtain ⟨_,_,step⟩ := bind_eq_ok step
    obtain ⟨_,_,step⟩ := bind_eq_ok step
    obtain ⟨_,_,step⟩ := bind_eq_ok step
    obtain ⟨_,_,step⟩ := bind_eq_ok step
    obtain ⟨_,_,step⟩ := bind_eq_ok step
    split at step <;> cases Result.ok_injective step
    · simp at tail
      exact tail.1 ▸ lt
    · have more := UScalar.add_equiv i 1#usize
      rw [inc] at more
      have hk := more.2.1
      exact next_bound (i := k) tail
  · simp at run
termination_by n.val - i.val
decreasing_by scalar_tac

def Valid (s : FreeSlots) := s.end.val = 2^20

theorem one {s t : FreeSlots} {a : Usize} (valid : Valid s) (run : s.next = ok (.Ok a,t)) :
    Fits a ∧ Valid t := by
  unfold FreeSlots.next at run
  obtain ⟨⟨res,j⟩,step,last⟩ := bind_eq_ok run
  simp at last
  obtain ⟨rfl,rfl⟩ := last
  exact ⟨LT.lt.trans_eq (show a.val < s.end.val from next_bound step) valid,valid⟩

private theorem take_bound {N : Usize} {s t : FreeSlots} {i : Usize} {a v : Std.Array Usize N}
    (valid : Valid s) (init : ∀ x ∈ a.val, Fits x)
    (run : FreeSlots.take_loop s a i = ok (.Ok v,t)) :
    Valid t ∧ ∀ x ∈ v.val, Fits x := by
  unfold FreeSlots.take_loop loop at run
  simp only [FreeSlots.take_loop.body] at run
  split at run
  · rename_i lt
    obtain ⟨flow,step,tail⟩ := bind_eq_ok run
    obtain ⟨⟨res,b⟩,next,step⟩ := bind_eq_ok step
    cases res with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      subst flow
      cases Result.ok_injective tail
    | Ok x =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at step
      obtain ⟨u,set,step⟩ := bind_eq_ok step
      obtain ⟨j,inc,step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      have more := UScalar.add_equiv i 1#usize
      rw [inc] at more
      have hj := more.2.1
      obtain ⟨fit,ok⟩ := one valid next
      have keep : ∀ y ∈ u.val, Fits y := by
        intro y mem
        have hu := post set (Array.update_spec a i x (by scalar_tac))
        rw [hu,Array.set_val_eq] at mem
        rcases List.mem_or_eq_of_mem_set mem with old | rfl
        · exact init y old
        · exact fit
      exact take_bound (i := j) ok keep tail
  · simp at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨valid,init⟩
termination_by N.val - i.val
decreasing_by scalar_tac

theorem take {s t : FreeSlots} {N : Usize} {v : Std.Array Usize N}
    (valid : Valid s) (run : FreeSlots.take N s = ok (.Ok v,t)) :
    Valid t ∧ ∀ x ∈ v.val, Fits x := by
  apply take_bound valid _ run
  intro x mem
  simp [Array.repeat] at mem
  rw [mem.2]
  exact show 0 < 2^20 by decide

abbrev Pairs := alloc.vec.Vec (Usize × Usize)

private theorem pair_bound {s t : FreeSlots} {i n : Usize} {a v : Pairs}
    (valid : Valid s) (size : a.val.length = i.val) (le : i.val ≤ n.val)
    (init : ∀ x ∈ a.val, Fits x.1 ∧ Fits x.2)
    (run : FreeSlots.pairs_loop s n a i = ok (.Ok v,t)) :
    v.val.length = n.val ∧ ∀ x ∈ v.val, Fits x.1 ∧ Fits x.2 := by
  unfold FreeSlots.pairs_loop loop at run
  simp only [FreeSlots.pairs_loop.body] at run
  split at run
  · rename_i lt
    obtain ⟨flow,step,tail⟩ := bind_eq_ok run
    obtain ⟨⟨res,b⟩,next,step⟩ := bind_eq_ok step
    cases res with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      subst flow
      cases Result.ok_injective tail
    | Ok x =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at step
      obtain ⟨l,hl,step⟩ := bind_eq_ok step
      obtain ⟨r,hr,step⟩ := bind_eq_ok step
      obtain ⟨u,add,step⟩ := bind_eq_ok step
      obtain ⟨j,inc,step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      have more := UScalar.add_equiv i 1#usize
      rw [inc] at more
      have hj : j.val = i.val+1 := more.2.1
      obtain ⟨ok,fit⟩ := take valid next
      have room : a.val.length < Usize.max := by scalar_tac
      have hu := post add (alloc.vec.Vec.push_spec a (l,r) room)
      refine pair_bound (i := j) ok (by rw [hu,List.length_append,size,hj]; rfl)
        (by scalar_tac) ?_ tail
      intro y mem
      rw [hu,List.mem_append,List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact init y old
      rw [post hl (Array.index_usize_spec x _ (by scalar_tac)),
        post hr (Array.index_usize_spec x _ (by scalar_tac))]
      exact ⟨fit _ (List.getElem_mem _),fit _ (List.getElem_mem _)⟩
  · simp at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨by scalar_tac,init⟩
termination_by n.val - i.val
decreasing_by scalar_tac

theorem collect {s t : FreeSlots} {n : Usize} {v : Pairs} (valid : Valid s)
    (run : s.pairs n = ok (.Ok v,t)) :
    v.val.length = n.val ∧ ∀ x ∈ v.val, Fits x.1 ∧ Fits x.2 :=
  pair_bound valid rfl (Nat.zero_le _) (by simp [alloc.vec.Vec.with_capacity]) run

end Ironwood.Verifier.Rust.PadSum
