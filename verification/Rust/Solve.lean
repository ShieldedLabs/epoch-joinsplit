import Rust.System
import Rust.FriendlyPoint
import Rust.LinkBatch

/-! Success of the translated Rust solver certifies a unique opening
of all terminal probes with the disclosed tail. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Gauss
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.terminal
open Ironwood.Outer.Terminal
open Draw (bind_eq_ok post)
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

variable {eqs : Slice outer.probes.Evaluation} {tail : Slice F128}
    {a : Fin 32 → Probe} {v : Tail F128} {out : Line}

theorem unique (input : Fold.All eqs a) (sent : tail.val = List.ofFn v)
    (run : outer.terminal.reconstruct eqs tail = ok (.Ok out)) :
    ∃ u : Head F128, out.val = List.ofFn u ++ List.ofFn v ∧
      ∀ z : Head F128, (∀ i, (a i).holds (join z v)) ↔ z = u := by
  have count : eqs.len = 32#usize := UScalar.eq_of_val_eq input.1
  simp only [outer.terminal.reconstruct,count,lift,alloc.vec.Vec.deref_mut,
    bind_ok,F128.ZERO] at run
  obtain ⟨sys,init,run⟩ := bind_eq_ok run
  have built := post init (build input sent)
  have size : sys.slice.val.length = (32#usize).val := built.1
  have widths : ∀ i (hi : i < sys.slice.val.length),
      sys.slice.val[i].val.length = (32#usize).val + 1 := by
    intro i hi
    let j : Fin 32 := ⟨i,hi.trans_eq built.1⟩
    exact (congrArg List.length (built.2 j hi)).trans (residual_size _ _)
  obtain ⟨⟨b,m⟩,reduce,run⟩ := bind_eq_ok run
  cases b
  · simp at run
  obtain ⟨upper,same⟩ := post reduce (forward _ size widths) rfl
  obtain ⟨cap,_,run⟩ := bind_eq_ok run
  obtain ⟨buf,resize,run⟩ := bind_eq_ok run
  have width : buf.val.length = (32#usize).val := by
    rw [post resize (alloc.vec.Vec.resize_spec _ _ _ _ rfl)]; rfl
  obtain ⟨head,backward,run⟩ := bind_eq_ok run
  obtain ⟨length,solved⟩ := post backward (back upper _ rfl buf width)
  obtain ⟨word,extend,run⟩ := bind_eq_ok run
  simp at run
  subst word
  have final := post extend (Native.extend_f128 _ _ (by
    rw [length,sent,List.length_ofFn]; scalar_tac))
  let u : Head F128 := coeff head
  have result : head.val = List.ofFn u := of_coeff length
  refine ⟨u,by rw [final,result,sent],?_⟩
  intro z
  refine (built.iff z).symm.trans ((same (augment z)).symm.trans ((solved z).trans ?_))
  change List.ofFn z = head.val ↔ _
  rw [result,List.ofFn_injective.eq_iff]

private theorem ordered {n : ℕ} (count : n = 5) (b : Fin 27 → Probe) (c : Fin n → Probe)
    (all : Fold.All eqs (Fin.append b c)) :
    ∃ a : Fin 32 → Probe, Fold.All eqs a ∧ ∀ h : Column F128,
      (∀ i, (a i).holds h) ↔ (∀ i, (b i).holds h) ∧ ∀ i, (c i).holds h := by
  subst n
  refine ⟨Fin.append b c,all,?_⟩
  intro h
  constructor
  · intro ok
    exact ⟨fun i => by simpa only [Fin.append_left] using ok (Fin.castAdd 5 i),
      fun i => by simpa only [Fin.append_right] using ok (Fin.natAdd 27 i)⟩
  rintro ⟨left,right⟩ i
  cases i using Fin.addCases (m := 27) (n := 5) with
  | left i => rw [Fin.append_left]; exact left i
  | right i => rw [Fin.append_right]; exact right i

private theorem fields {x : Exit F128} {pending : Fold.Buffer}
    (input : Fold.Exit pending x) (count : x.count = 5) :
    ∃ a : Fin 32 → Probe, Fold.All pending.deref a ∧ ∀ h : Column F128,
      (∀ i, (a i).holds h) ↔ (∀ i, (x.anchors i).holds h) ∧ ∀ i, (x.fresh i).holds h := by
  apply ordered count x.anchors x.fresh
  simp only [Fold.All,alloc.vec.Vec.deref,Slice.from_val]
  exact input.all

theorem reconstruct {x : Exit F128} {pending : Fold.Buffer}
    (input : Fold.Exit pending x) (count : x.count = 5) (sent : tail.val = List.ofFn v)
    (run : outer.terminal.reconstruct pending.deref tail = ok (.Ok out)) :
    ∃ h, Ironwood.Outer.Terminal.reconstruct x v = some h ∧
      out.val = List.ofFn (h Fin.elim0 ∘ (Drift.Coding.index 7).symm) := by
  obtain ⟨a,packed,split⟩ := fields input count
  obtain ⟨u,result,iff⟩ := unique packed sent run
  let fits (z : Head F128) :=
    (∀ i, (x.anchors i).holds (join z v)) ∧ ∀ i, (x.fresh i).holds (join z v)
  have fit_iff (z : Head F128) : fits z ↔ z = u :=
    (split (join z v)).symm.trans (iff z)
  have one : ∃! z, fits z := ⟨u,(fit_iff u).mpr rfl,fun z => (fit_iff z).mp⟩
  refine ⟨join u v,?_,?_⟩
  · rw [← Boundary.solve_eq,Boundary.solve,dite_eq_left (And.intro count one),
      (fit_iff _).mp one.exists.choose_spec]
  · rw [result,← joined]
    congr 1
    funext i
    simp only [Function.comp_apply,join,Equiv.apply_symm_apply]
    rfl

end Ironwood.Verifier.Rust.Gauss
