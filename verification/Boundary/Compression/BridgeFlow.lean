import Boundary.Compression.Later

/-! Bridge queries have no extra entropy source. One private response,
two mixing coefficients, the complete weight vector and each mask trial
are sampled by their own ideal key with unused bits from the raw tape. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Speculation
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 6000

structure Family (n : ℕ) (R : Type) where
  input : Block → Composition.Key
  split : ∀ b, Batch n ≃ Composition.Answer (input b) × R
  limit : n < 2^64
  locality : ∀ b, Local (split b)

variable {n : ℕ} {R : Type} (a : Family n R) (s : Online.Stamp) (p : Online.EntryPin)

def Family.ticket (b : Block) : Ticket b :=
  Ticket.ofSplit b (Bridge.request s p (a.input b)) (by simp [Bridge.request])
    (by simp [Bridge.request,pinRequest]) (by simp [Bridge.request,initialRequest])
    (a.split b) a.limit (a.locality b) (Uniform.equiv (Equiv.refl _))

def Family.ask (next : ∀ b, Composition.Answer (a.input b) → Flow) : Flow :=
  .draw (a.ticket s p) next

def Family.value (f : Channel.Table) (b : Block) := (a.split b (stream f b n)).1

theorem Family.ready {u : Online.Log} {b : Block}
    (prior : u.lookup (pinRequest s) = some p.points) : (a.ticket s p b).ready u := by
  intro j w hit
  change Online.Context.bridge s p = .inner j w ∨ Online.Context.bridge s p = .bridge j w at hit
  simp only [Online.Context.bridge.injEq,reduceCtorEq,false_or] at hit
  obtain ⟨rfl,rfl⟩ := hit
  exact prior

variable {g : Context} {b : Block} {P : Channel.Table → Prop}
  {next : ∀ b, Composition.Answer (a.input b) → Flow}

theorem Trail.bridge (pos : Trail g b.1 (a.ask g.stamp g.pin next) P)
    (seen : Logged g b n)
    (name : ∀ f, P f → Bridge.Names f (a.input b) b) :
    g.ideal.lookup (Bridge.request g.stamp g.pin (a.input b)) = some (a.value g.table b) ∧
    Trail g (Bridge.resume g.table b) (next b (a.value g.table b)) (extend P g.table b) := by
  obtain ⟨c,walk⟩ := g.walk
  have names := unique_bridge (s := g.stamp) (p := g.pin) (h := g.ideal)
    g.start g.consistent (name g.table (by
      obtain ⟨_,_,_,prior⟩ := pos
      exact prior _ (fun _ _ => rfl)))
  have hit : Recognized g.domain (select g.start) g.raw g.ideal b (a.ticket g.stamp g.pin b) := by
    obtain ⟨ks,here,pin,prior⟩ := pos
    apply here.recognized g.good rfl
    intro m u past
    refine ⟨⟨?_,?_,fun _ _ => trivial⟩,a.ready _ _ (pin m u past)⟩
    · intro j w k eq
      have imp : Online.Context.bridge g.stamp g.pin = .inner j w := congrArg Sigma.fst eq
      contradiction
    · intro j w k eq f ok
      change Bridge.request g.stamp g.pin (a.input b) = Bridge.request j w k at eq
      obtain ⟨eqs,eqp⟩ := Online.Context.bridge.inj (congrArg Sigma.fst eq)
      subst j w
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
      exact name f (prior f (past.agree ok g.consistent))
  have used := present.mpr ⟨_,Log.mem_of_lookup (seen 0),family_key ..⟩
  obtain ⟨y,read,eq⟩ := walk.assigned names hit used
  let tape := Entry.table (Raw.history (Online.raw g.ideal))
  have same : stream g.table b n =
      stream (applyTable (install (a.split b) identity b y) tape) b n :=
    Walk.stream_eq (plan := schedule g.domain (select g.start)) walk eq seen
  have val : a.value g.table b = y := by
    rw [Family.value,same]
    exact congrArg Prod.fst (reveals _ (a.locality b) a.limit (c := identity) (b := b)
      (fun _ => rfl) y tape)
  rw [val]
  exact ⟨read,Trail.draw (pick := a.ticket g.stamp g.pin) pos (seen 0) names read⟩

end Ironwood.Boundary.Simulator.Flow
