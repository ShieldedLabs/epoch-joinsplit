module
public import Ironwood.Outer.Chain

/-! On a successful extraction the folds pass the witness back unchanged.
Only disclosure at the two links and the terminal computes a new table. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Binary Folding

variable {F I D : Type} [Field F] [Fintype F] [Fintype I] {s : Shape}
    (O : D → Type) (v : View F I s.m s.depth) (bad : Pins F s → Prop)

private theorem step_back {n l x m t u}
    (found : (step O v bad n).extract l x m t = some u) : t = u := by
  obtain ⟨_,f,one⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp f
  obtain ⟨_,f,two⟩ := Option.bind_eq_some_iff.mp f
  exact (Option.some.inj f).trans ((Option.some.inj two).trans (Option.some.inj one))

private theorem rounds_back {n l x m t u}
    (found : (rounds O v bad n).extract l x m t = some u) : t = u := by
  induction n with
  | zero => exact Option.some.inj found
  | succ n ih =>
    rw [rounds] at found
    obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,last,first⟩ := Option.bind_eq_some_iff.mp f
    exact (ih last).trans (step_back O v bad first)

theorem stage_back {l x m t u}
    (found : (reduceStage O v bad).extract l x m t = some u) : t = u := by
  obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,last,entry⟩ := Option.bind_eq_some_iff.mp f
  refine (rounds_back O v bad last).trans ?_
  obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp entry
  obtain ⟨_,attached,keep⟩ := Option.bind_eq_some_iff.mp f
  simp only [initialPin,retain] at keep
  split at keep
  · exact (Option.some.inj attached).trans (Option.some.inj keep)
  · contradiction

variable {K : Type} [Fintype K] {a b : Shape} {j : ℕ} (L : Link F I K a b j)

theorem Link.through_back {l x m t u}
    (found : (L.through O).extract l x m t = some u) :
    recover L.old L.decode x (L.layout.symm t) = some u := by
  obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,last,link⟩ := Option.bind_eq_some_iff.mp f
  have eq := rounds_back _ L.next L.bad last
  subst t
  obtain ⟨_,pin,f⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_,f,back⟩ := Option.bind_eq_some_iff.mp f
  obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp f
  obtain ⟨_,f,read⟩ := Option.bind_eq_some_iff.mp f
  obtain ⟨_,_,f⟩ := Option.bind_eq_some_iff.mp f
  obtain ⟨_,att,mix⟩ := Option.bind_eq_some_iff.mp f
  simp only [pinNext,EntryPoint.pin,Algo.replay,Option.bind_eq_some_iff] at pin back
  obtain ⟨_,_,p⟩ := pin
  cases Option.some.inj p
  cases Option.some.inj att
  cases Option.some.inj mix
  cases Option.some.inj back
  exact read

end Ironwood.Outer
