import Boundary.Compression.OuterSplit
import Boundary.Compression.Later

/-! A named outer trial consumes one ideal answer. The local split
uses only residual bits of the actual raw counters. Closing queries
may depend on earlier CVs fixed by the current ancestry. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Speculation
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 6000

structure Outside where
  input : Block → Simulator.Request
  bound : ∀ b, nameOf (input b) ≠ .free
  split : ∀ b, Split (Online.Oracle (input b))
  limit : ∀ b, (split b).more < 2^64

variable (a : Outside) (b : Block)

theorem Outside.structured : (a.input b).1 ≠ .raw := by
  have h := a.bound b
  generalize a.input b = q at *
  rcases q with ⟨j,x⟩
  intro r
  change j = _ at r
  subst j
  exact h rfl

theorem Outside.later (s : Online.Stamp) (p : Online.EntryPin) :
    ¬ ((a.input b).1 = .inner s p ∨ (a.input b).1 = .bridge s p) := by
  have h := a.bound b
  generalize a.input b = q at *
  rcases q with ⟨j,x⟩
  intro eq
  rcases eq with r | r <;> change j = _ at r <;> subst j <;> exact h rfl

def Outside.ticket : Ticket b :=
  Ticket.ofSplit b (a.input b) (a.structured b)
    (fun _ eq => a.bound b (by rw [eq]; rfl))
    (fun _ _ _ eq => a.bound b (by rw [eq]; rfl))
    (a.split b).iso (a.limit b) (a.split b).local_bits (Uniform.equiv (Equiv.refl _))

def Outside.ask (next : ∀ b, Online.Oracle (a.input b) → Flow) : Flow :=
  .draw a.ticket next

def Outside.value (f : Channel.Table) (b : Block) := (a.split b).read f b

variable {g : Context} {b : Block} {P : Channel.Table → Prop}
  {next : ∀ b, Online.Oracle (a.input b) → Flow}

theorem Trail.outside (pos : Trail g b.1 (a.ask next) P)
    (seen : Logged g b (a.split b).more)
    (name : ∀ f, P f → (nameOf (a.input b)).matches f b) :
    g.ideal.lookup (a.input b) = some (a.value g.table b) ∧
    Trail g (Bridge.resume g.table b) (next b (a.value g.table b)) (extend P g.table b) := by
  obtain ⟨c,walk⟩ := g.walk
  have names := unique_outer (h := g.ideal) g.start g.consistent (a.bound b)
    (name g.table (by
      obtain ⟨_,_,_,prior⟩ := pos
      exact prior _ (fun _ _ => rfl)))
  have hit : Recognized g.domain (select g.start) g.raw g.ideal b (a.ticket b) := by
    obtain ⟨ks,here,pin,prior⟩ := pos
    apply here.recognized g.good rfl
    intro m u past
    refine ⟨⟨?_,?_,fun f ok => name f (prior f (past.agree ok g.consistent))⟩,
      fun s p eq => False.elim (a.later b s p eq)⟩
    · exact fun s p _ eq => False.elim (a.later b s p (.inl (congrArg Sigma.fst eq)))
    · exact fun s p _ eq => False.elim (a.later b s p (.inr (congrArg Sigma.fst eq)))
  have used := present.mpr ⟨_,Log.mem_of_lookup (seen 0),family_key ..⟩
  obtain ⟨y,read,eq⟩ := walk.assigned names hit used
  let tape := Entry.table (Raw.history (Online.raw g.ideal))
  have same : stream g.table b (a.split b).more =
      stream (applyTable (install (a.split b).iso identity b y) tape) b (a.split b).more :=
    Walk.stream_eq (plan := schedule g.domain (select g.start)) walk eq seen
  have val : a.value g.table b = y := by
    rw [Outside.value,Split.read,same]
    exact congrArg Prod.fst (reveals _ (a.split b).local_bits (a.limit b)
      (c := identity) (b := b) (fun _ => rfl) y tape)
  rw [val]
  exact ⟨read,Trail.draw (pick := a.ticket) pos (seen 0) names read⟩

theorem Trail.absorb {k : Key} {cont : Key → Flow} (pos : Trail g k.1 (.absorb cont) P)
    (used : g.raw.lookup k = some (g.table k)) :
    Trail g (g.table k).1 (cont k) (fun f => P f ∧ f k = g.table k) := by
  obtain ⟨ks,here,pin,prior⟩ := pos
  refine ⟨ks ++ [k],here.absorb used,pin.extend,?_⟩
  intro f h
  exact ⟨prior f (fun i hi => h i (List.mem_append_left _ hi)),
    h k (List.mem_append_right _ (List.mem_singleton_self _))⟩

end Ironwood.Boundary.Simulator.Flow
