module
public import Ironwood.Outer.Link

/-! Honest replay. The full old encoding implies every sampled opening,
even though soundness allows arbitrary partial words on both sides. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Link
open DriftLab Binary Folding EntryPoint
open scoped Classical

theorem search_replay {Q A : Type} [DecidableEq Q] {R : Q → Type} {n : ℕ} [NeZero n]
    (ask : Trial → Algo R (Fin n × A)) (l : Log R) {is : List Trial} {i : Trial}
    (run : (search ask is).replay l = some i) : ∃ c, (ask i).replay l = some c := by
  induction is with
  | nil =>
    simp only [search,Algo.replay_bind,Option.bind_eq_some_iff,Algo.replay,
      Option.some.injEq] at run
    obtain ⟨c,h,rfl⟩ := run
    exact ⟨c,h⟩
  | cons j is ih =>
    rw [search,Algo.replay_bind,Option.bind_eq_some_iff] at run
    obtain ⟨c,h,run⟩ := run
    split at run
    · change some j = some i at run
      cases run
      exact ⟨c,h⟩
    · exact ih run

variable {F I K D : Type} {a b : Shape} {j : ℕ} (O : D → Type)
    [Field F] [Fintype F] [Fintype I] [Fintype K] (L : Link F I K a b j)
    (t : Table F b.m b.depth)

def exitOK (x : State F a 0) (h : Table F a.m 0) :=
  L.layout h = t ∧ Wire.linear x ∧ x.exact h ∧
    (∀ i, L.old.matchesAt x.path h i) ∧ L.next.cutoff < (L.next.support .start t).card

omit [Fintype F] in
/-- Obtain the link precondition from the previous honest fold invariant. -/
theorem of_exit {original : Table F a.m a.depth} {x : State F a 0} {h : Table F a.m 0}
    (inv : Wire.valid L.old original x h) (ok : x.ok)
    (word : ∀ i, L.old.matchesAt .start original i)
    (next : L.next.cutoff < (L.next.support .start (L.layout h)).card) :
    L.exitOK (L.layout h) x h := by
  refine ⟨rfl,inv.2,inv.1.2.2 ok,?_,next⟩
  rw [← inv.1.2.1]
  exact L.full original word x

def markedOK (z : Context F a b) (u : Table F b.m b.depth) :=
  u = t ∧ z.2.agrees L.next t ∧ Wire.linear z.1 ∧ z.1.exact (L.layout.symm t) ∧
    ∀ i, L.old.matchesAt z.1.path (L.layout.symm t) i

def mixedOK (z : Binary.Sum F b.m b.depth × Pin F b) (u : Table F b.m b.depth) :=
  u = t ∧ z.2.agrees L.next t ∧ z.1.quadratic = 0 ∧
    (z.1.holds t ∨ z.1 = ⟨0,0,1⟩)

omit [Fintype F] [Fintype I] in
theorem opens (y : Opened F I a b j) {u} (h : L.markedOK t y.prior u)
    (tag : y.sample.1 = 0) : L.validOpen y ∧ (L.batch y).exact t := by
  obtain ⟨_,_,lin,pass,all⟩ := h
  have ok : L.validOpen y := by
    refine ⟨pass.1,lin,tag,fun i => ?_⟩
    rw [(L.leaf_iff y _ i).mp (all _)]
    rfl
  exact ⟨ok,(L.batch_iff y t ok).mpr ⟨pass,fun i => all _⟩⟩

omit [Fintype F] [Fintype I] in
theorem successful (y : Opened F I a b j) {u} (h : L.markedOK t y.prior u)
    (c : Mix y) (queryTag : y.sample.1 = 0) (mixTag : c.1 = 0) :
    (L.claim y c).holds t := by
  obtain ⟨ok,exact⟩ := L.opens t y h queryTag
  rw [claim,ite_eq_left ⟨ok,mixTag⟩]
  exact (L.batch y).honest _ exact _

theorem pinNext_honest : Preserves (L.pinNext O) (L.exitOK t) (L.markedOK t) := by
  rintro l x h m u ⟨rfl,lin,pass,all,enough⟩ run
  simp only [pinNext,pin,Algo.replay,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨p,hp,rfl,rfl⟩ := run
  refine ⟨(x,⟨p,fun i => eval (p i) (L.layout h)⟩),by simp [pinNext,pin,Algo.replay,hp],
    rfl,⟨enough,fun _ => rfl⟩,lin,?_⟩
  erw [LinearEquiv.symm_apply_apply]
  exact ⟨pass,all⟩

theorem sample_honest : Preserves (L.sample O) (L.markedOK t)
    (fun y => L.markedOK t y.prior) := by
  intro l z h i u inv run
  simp only [sample,Algo.replay_bind,Option.bind_eq_some_iff,Algo.replay,Option.some.injEq] at run
  obtain ⟨i,hs,rfl,rfl⟩ := run
  obtain ⟨c,hc⟩ := search_replay _ _ hs
  simp [Algo.replay] at hc
  exact ⟨⟨z,i.1,reveal c⟩,by simp [sample,Algo.replay,hc],inv⟩

omit [Fintype F] [Fintype I] in
theorem mix_honest : Preserves (L.mix O) (fun y => L.markedOK t y.prior) (L.mixedOK t) := by
  intro l y h i u inv run
  simp only [mix,Algo.replay_bind,Option.bind_eq_some_iff,Algo.replay,Option.some.injEq] at run
  obtain ⟨i,hs,rfl,rfl⟩ := run
  obtain ⟨c,hc⟩ := search_replay _ _ hs
  simp [Algo.replay] at hc
  refine ⟨(L.claim y c,y.prior.2),by simp [mix,Algo.replay,hc],inv.1,inv.2.1,?_,?_⟩
  · unfold claim
    split <;> rfl
  · by_cases ok : L.validOpen y ∧ c.1 = 0
    · exact Or.inl (L.successful t y inv c ok.1.2.2.1 ok.2)
    · exact Or.inr (ite_eq_right ok)

omit [Fintype I] in
theorem attach_honest : Preserves (EntryPoint.attach L.next (Result (I := I) (j := j)
    (a := a) (b := b) (F := F) O) L.bad) (L.mixedOK t)
    (fun x u => Wire.valid L.next t x u ∨ x.input = ⟨0,0,1⟩) := by
  rintro l ⟨x,p⟩ h m u ⟨rfl,⟨enough,answers⟩,lin,pass⟩ run
  change some ((),h) = some (m,u) at run
  cases run
  refine ⟨start (s := b) x p.points p.values,rfl,?_⟩
  rcases pass with ok | fail
  · exact Or.inl ⟨⟨⟨⟨ok,enough⟩,answers⟩,rfl,
      fun tag => ⟨tag,ok,answers,fun i => Fin.elim0 i⟩⟩,lin⟩
  · exact Or.inr fail

theorem honest : Preserves (L.reduce O) (L.exitOK t)
    (fun x u => Wire.valid L.next t x u ∨ x.input = ⟨0,0,1⟩) :=
  (L.pinNext_honest O t).compose ((L.sample_honest O t).compose
    ((L.mix_honest O t).compose (L.attach_honest O t)))

end Ironwood.Outer.Link
