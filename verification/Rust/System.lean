import Rust.Residual

/-! The translated reconstruction loop builds one augmented equation
per probe, in the order of the actual pending buffer. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Gauss
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.terminal
open Ironwood.Outer.Terminal
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {eqs : Slice outer.probes.Evaluation} {tail : Slice F128}
    {a : Fin 32 → Probe} {v : Tail F128}

def Built (a : Fin 32 → Probe) (v : Tail F128) (sys : List Line) :=
  sys.length = 32 ∧ ∀ j : Fin 32, ∀ h : j.val < sys.length,
    sys[j.val].val = residualLine (a j) v

theorem build (input : Fold.All eqs a) (sent : tail.val = List.ofFn v) :
    reconstruct_loop0 eqs tail 32#usize (alloc.vec.Vec.with_capacity Line 32#usize)
      0#usize ⦃ out => Built a v out.val ⦄ := by
  have size := input.1
  unfold reconstruct_loop0
  apply loop.spec_decr_nat (fun q => 32 - q.2.val)
    (fun q => q.2.val ≤ 32 ∧ q.1.val.length = q.2.val ∧
      ∀ j : Fin 32, ∀ h : j.val < q.1.val.length,
        q.1.val[j.val].val = residualLine (a j) v)
  · rintro ⟨sys,i⟩ ⟨le,len,done⟩
    dsimp only at *
    simp only [reconstruct_loop0.body]
    split
    · have lt : i.val < 32 := by scalar_tac
      let j : Fin 32 := ⟨i.val,lt⟩
      step as ⟨e,he⟩
      obtain ⟨b,hb,packed⟩ := input.2 j
      rw [List.getElem?_eq_getElem (by omega),← he,Option.some.injEq] at hb
      subst b
      apply spec_bind (table packed)
      intro w data
      have width : w.val.length = 128 := by rw [data,weights,List.length_ofFn]
      step as ⟨xs,hx,_⟩
      have slice : xs.val = (weights (a j)).drop 32 := by rw [hx,data]
      apply spec_bind (Native.dot_eq xs tail (by rw [slice,sent,weights,List.length_drop,
        List.length_ofFn,List.length_ofFn]))
      intro y dot
      rw [Native.xor_eq,bind_ok,alloc.vec.Vec.truncate,bind_ok]
      step as ⟨line,lineEq⟩
      have lineData : line.val = residualLine (a j) v := by
        rw [lineEq,alloc.vec.Vec.from_val,data,dot,slice,sent,packed.2]; rfl
      step as ⟨next,added⟩
      step as ⟨k,inc⟩
      refine ⟨by omega,by simp [added,len,inc],?_,by omega⟩
      intro r hr
      simp only [added,List.length_append,List.length_singleton] at hr
      by_cases old : r.val < sys.val.length
      · simp only [added,List.getElem_append_left old]
        exact done r old
      have hit : r = j := Fin.ext (show r.val = i.val by omega)
      subst r
      simp only [added,List.getElem_append_right (le_refl sys.val.length),
        show j.val = sys.val.length by exact len.symm,Nat.sub_self,List.getElem_cons_zero]
      exact lineData
    · have endAt : i.val = 32 := by scalar_tac
      exact (spec_ok _).mpr ⟨len.trans endAt,done⟩
  · simp [alloc.vec.Vec.with_capacity]

theorem Built.iff {sys : List Line} (built : Built a v sys) (u : Head F128) :
    solves sys (augment u) ↔ ∀ i, (a i).holds (join u v) := by
  have size := built.1
  constructor
  · intro ok i
    have h : i.val < sys.length := by omega
    exact (residual (built.2 i h) u).mp (ok _ (List.getElem_mem _))
  · intro ok line mem
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem mem
    exact (residual (built.2 ⟨k,by omega⟩ hk) u).mpr (ok _)

end Ironwood.Verifier.Rust.Gauss
