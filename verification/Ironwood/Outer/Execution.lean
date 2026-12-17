module
public import Ironwood.Outer.Chain

/-! Split one composed honest replay at a reduction boundary. All segments
refer to the same log, in the appropriate order of the query families. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Binary Folding
open scoped Classical

section
variable {Q R : Type} {O : Q → Type} {P : R → Type} [DecidableEq Q] [DecidableEq R]
    {A B C : Boundary O} {M N : Type} (r : Reduction A B M)

structure Segment (l : Log O) (x : A.Public) (t : A.Private) (m : M)
    (y : B.Public) (u : B.Private) : Prop where
  prove : (r.prove x t).replay l = some (m,u)
  reduce : (r.reduce x m).replay l = some y

theorem separate (s : Reduction B C N) {l x t m u}
    (run : ((r.compose s).prove x t).replay l = some (m,u)) :
    ∃ y h, Segment r l x t m.1 y h ∧ (s.prove y h).replay l = some (m.2,u) := by
  simp only [Reduction.compose,Algo.replay_bind,Option.bind_eq_some_iff,Prod.exists,
    Algo.replay,Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨i,h,p,y,v,j,u',z,rfl,rfl⟩ := run
  exact ⟨y,h,⟨p,v⟩,z⟩

variable {r}

theorem Segment.post {l x t m y u H G} (seg : Segment r l x t m y u)
    (ok : Preserves r H G) (inv : H x t) : G y u := by
  obtain ⟨_,run,post⟩ := ok l x t m u inv seg.prove
  rw [seg.reduce,Option.some.injEq] at run
  exact run.symm ▸ post

theorem Segment.localize (e : Rename O P) {l x t m y u}
    (seg : Segment (e.move r) l x t m y u) : Segment r (e.log.symm l) x t m y u := by
  obtain ⟨l,rfl⟩ := e.log.surjective l
  obtain ⟨p,v⟩ := seg
  simp only [Rename.move,e.replay] at p v
  rw [Equiv.symm_apply_apply]
  exact ⟨p,v⟩

end

variable {F I D : Type} [Field F] [Fintype F] [Fintype I] {a : Shape}

def Full {m b : ℕ} (v : View F I m b) (t : Table F m b) :=
  ∀ i, v.matchesAt .start t i

omit [Fintype F] in
theorem Full.enough {m b : ℕ} {v : View F I m b} {t : Table F m b}
    (all : Full v t) (size : v.cutoff < Fintype.card I) :
    v.cutoff < (v.support .start t).card := by
  simpa [View.support,show ∀ i, v.matchesAt .start t i from all] using size

/-- The input carried at exit records whether the incoming link rejected. -/
theorem rounds_input (O : D → Type) (v : View F I a.m a.depth) (bad : Pins F a → Prop)
    (n : ℕ) {l x m y} (run : ((rounds O v bad n).reduce x m).replay l = some y) :
    y.input = x.input := by
  induction n with
  | zero =>
    change some x = some y at run
    cases run
    rfl
  | succ n ih =>
    rw [rounds,Reduction.compose,Algo.replay_bind,Option.bind_eq_some_iff] at run
    obtain ⟨z,h,tail⟩ := run
    refine (ih tail).trans ?_
    erw [step_reduce] at h
    simp only [Folding.round,draws,Algo.bind,Algo.replay,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,eq⟩ := h
    cases eq
    rfl

namespace Link
variable {K : Type} [Fintype K] {b : Shape} {j : ℕ}
    (O : D → Type) (L : Link F I K a b j)

theorem through_honest {l x h m y u} (seg : Segment (L.through O) l x h m y u)
    {original} (inv : Wire.valid L.old original x h) (ok : x.ok)
    (word : Full L.old original) (next : Full L.next (L.layout h))
    (size : L.next.cutoff < Fintype.card K) (pass : y.input ≠ ⟨0,0,1⟩) :
    Wire.valid L.next (L.layout h) y u := by
  obtain ⟨z,t,link,tail⟩ := separate _ _ seg.prove
  have run := seg.reduce
  simp only [through,Reduction.compose,Algo.replay_bind,link.reduce,Option.bind_some] at run
  have start := link.post (L.honest O _) (L.of_exit inv ok word (next.enough size))
  have entry := start.resolve_right fun bad => pass ((rounds_input _ _ _ _ run).trans bad)
  exact Segment.post ⟨tail,run⟩ (rounds_honest _ _ _ _ _) entry

end Link

namespace Chain
variable {a b : Schedule} {E : Type} [Field E] [Fintype E] (c : Chain a b E) (O : D → Type)
set_option synthInstance.maxSize 2048

private theorem enough (s : Schedule) (small : s.cutoff < s.positions) :
    s.cutoff < Fintype.card s.Position := by
  rw [Fintype.card_fin]
  exact small

def passed {s : Shape} (x : State E s 0) :=
  x.ok ∧ x.input ≠ ⟨0,0,1⟩

/-- The statement and both re-encodings are honest. Fold and link tags
pass, and the final restricted evaluation map is invertible. -/
def ready (t : Table E a.shape.m a.shape.depth) (x : State E a.shape 0)
    (y : State E b.shape 0) (z : Terminal.Exit E) :=
  let u := c.left (x.path.apply t)
  let v := c.right (y.path.apply u)
  Full c.middle.view u ∧
  Full c.last.view v ∧ x.ok ∧ passed y ∧ passed z ∧ Terminal.regular z

/-- The terminal verifier rejects singular systems. For honest inputs
and successful earlier draws, only the final tag remains to be checked. -/
theorem honest (size₁ : a.cutoff < a.positions) (size₂ : b.cutoff < b.positions)
    {l : Log (Routes.oracle O E a b)} (claim : Binary.Sum E a.shape.m a.shape.depth)
    (t : Table E a.shape.m a.shape.depth) (linear : claim.quadratic = 0) (holds : claim.holds t)
    (full : Full c.start.view t) {m}
    (gen : ((c.protocol O).prove claim t).replay l = some (m,())) :
    let result := ((c.protocol O).verify claim m).replay l
    let msg := m.2.2.2
    ∃ x y z,
      ((c.first O).reduce claim m.1).replay l = some x ∧
      ((c.second O).reduce x m.2.1).replay l = some y ∧
      ((c.third O).reduce y m.2.2.1).replay l = some z ∧
      (¬Terminal.regular z → result = some False) ∧
      (c.ready t x y z →
        ∃ answer, (Terminal.ask (Routes.rest₄ O E a b) z msg.1 msg.2).replay
          ((Routes.terminal O E a b).log.symm l) = some answer ∧ result = some (answer.1 = 0)) := by
  obtain ⟨x,h₁,s₁,rest⟩ := separate _ _ gen
  obtain ⟨y,h₂,s₂,rest⟩ := separate _ _ rest
  obtain ⟨z,h₃,s₃,last⟩ := separate _ _ rest
  refine ⟨x,y,z,s₁.reduce,s₂.reduce,s₃.reduce,?_⟩
  let log := (Routes.terminal O E a b).log.symm l
  have terminalRun (p : Algo (Join (Routes.T E) (Routes.rest₄ O E a b)) Prop) :
      ((Routes.terminal O E a b).algo p).replay l = p.replay log := by
    simpa only [log,Equiv.apply_symm_apply] using (Routes.terminal O E a b).replay p log
  simp only [Reduction.verify,protocol,Reduction.compose,Algo.replay_bind,s₁.reduce,
    s₂.reduce,s₃.reduce,Option.bind_some,Chain.terminal,Rename.move,terminalRun]
  constructor
  · intro bad
    simp only [Terminal.finish,(Terminal.reject _ _).mpr bad,Algo.replay,Option.bind_some,id_eq]
  rintro ⟨next,lastWord,ok₁,⟨ok₂,pass₂⟩,⟨ok₃,pass₃⟩,reg⟩
  have live₁ := (s₁.localize (Routes.first O E a b)).post (a.honest _ _ _ t)
    ⟨⟨⟨holds,full.enough (enough a size₁)⟩,rfl⟩,linear⟩
  obtain rfl := live₁.1.2.1
  have live₂ := Link.through_honest _ _ (s₂.localize (Routes.second O E a b))
    live₁ ok₁ full next (enough b size₂) pass₂
  obtain rfl := live₂.1.2.1
  have live₃ := Link.through_honest _ _ (s₃.localize (Routes.third O E a b))
    live₂ ok₂ next lastWord (enough Third.schedule (by decide)) pass₃
  have replay := (Routes.terminal O E a b).replay
    ((Terminal.finish (Routes.rest₄ O E a b) c.last.view
      c.last.decode).prove z h₃) log
  rw [show (Routes.terminal O E a b).log log = l from Equiv.apply_symm_apply _ _] at replay
  obtain ⟨_,answer,hc,done⟩ := Terminal.honest (Routes.rest₄ O E a b) c.last.view
    c.last.decode z h₃ live₃ lastWord ok₃ reg (replay.symm.trans last)
  exact ⟨answer,hc,by erw [done]; rfl⟩

end Chain
end Ironwood.Outer
