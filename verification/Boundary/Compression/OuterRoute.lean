import Boundary.Compression.OuterIssue

/-! Typed routes from a stage to its own ideal log. A route only
renames keys and transports the answer. The equations for probes
and closes enforce a single origin for the whole adaptive round. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Folding Security FieldStream Ironwood.Inner
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000

structure Route (Q : Type) (O : Q → Type) [DecidableEq Q] where
  query : Q → Simulator.Request
  localLog : Online.Log → DriftLab.Log O
  answer : ∀ q, Online.Oracle (query q) ≃ O q
  lookup : ∀ l q, (localLog l).lookup q = (l.lookup (query q)).map (answer q)

namespace Route
variable {Q : Type} {O : Q → Type} [DecidableEq Q] (r : Route Q O)
    (q : Block → Q) (named : ∀ b, nameOf (r.query (q b)) ≠ .free)
    (s : ∀ b, Split (O (q b))) (small : ∀ b, (s b).more < 2^64)

def outside : Outside where
  input b := r.query (q b)
  bound := named
  split b := (s b).map (r.answer (q b)).symm
  limit := small

def ask (k : ∀ b, O (q b) → Flow) :=
  (r.outside q named s small).ask fun b y => k b (r.answer (q b) y)

theorem read {g : Context} {b : Block} {P : Channel.Table → Prop} {k : ∀ b, O (q b) → Flow}
    (pos : Trail g b.1 (r.ask q named s small k) P)
    (seen : Logged g b (s b).more)
    (name : ∀ f, P f → (nameOf (r.query (q b))).matches f b) :
    (r.localLog g.ideal).lookup (q b) = some ((s b).read g.table b) ∧
    Trail g (Bridge.resume g.table b) (k b ((s b).read g.table b)) (extend P g.table b) := by
  unfold ask at pos
  obtain ⟨hit,after⟩ := pos.outside (r.outside q named s small) seen name
  rw [r.lookup]
  change g.ideal.lookup (r.query (q b)) = some ((r.answer (q b)).symm ((s b).read g.table b)) at hit
  rw [hit,Option.map_some,Equiv.apply_symm_apply]
  refine ⟨rfl,?_⟩
  change Trail _ _ (k b (r.answer (q b) ((r.answer (q b)).symm ((s b).read g.table b)))) _ at after
  rwa [Equiv.apply_symm_apply] at after

end Route

structure Lane (s : Shape) {D : Type} (O : D → Type)
    extends Route (Outer.Key GF128 s D) (Outer.Answer GF128 s O) where
  probe : ∀ {n} (x : State GF128 s (n+1)) a id,
    nameOf (query (.probes x a id)) = direct id
  close : ∀ {n} (x : State GF128 s (n+1)) a id p e i,
    nameOf (query (.close x a id p e i)) = .fixed id (closing e i)
  positive : 0 < s.workBits
  fit : s.workBits+7 ≤ 64
  short : ∀ n, n < s.depth → (Split.probes s n).more < 2^64 ∧
    Split.workMore (Split.count s n) < 2^64

namespace Lane
open Outer

private theorem sizes {s : Shape}
    (h : s.m ≤ 16) (d : s.depth ≤ 5) (f : ∀ n, s.fresh n ≤ 5) (n : ℕ) (lt : n < s.depth) :
    (Split.probes s n).more < 2^64 ∧ Split.workMore (Split.count s n) < 2^64 := by
  have m := Nat.mul_le_mul (f n) (show n+s.m ≤ 20 by omega)
  change Split.plainMore (s.fresh n * (n+s.m)) < 2^64 ∧ _
  have c : Split.count s n ≤ 6 := by
    have cap := f n
    cases n <;> simp only [Split.count] <;> omega
  unfold Split.plainMore Split.workMore
  omega

def first (a : Online.Stamp) : Lane First.shape Routes.Closed where
  query q := ⟨.first a,q⟩
  localLog l := Outer.Family.slice l (.first a)
  answer _ := Equiv.refl _
  lookup l q := (Outer.Family.lookup l (.first a) q).trans (congrFun Option.map_id _).symm
  probe _ _ _ := rfl
  close _ _ _ _ _ _ := rfl
  positive := by decide
  fit := by decide
  short := sizes (by decide) (by decide) (fun _ => by change 4 ≤ 5; decide)

def second (a b : Online.Stamp) : Lane Second.shape (Link.Result
    (F := GF128) (I := First.schedule.Position) (a := First.shape) (b := Second.shape)
    (j := First.schedule.queries) Routes.Closed) where
  query q := ⟨.second a b,q⟩
  localLog l := Outer.Family.slice l (.second a b)
  answer _ := Equiv.refl _
  lookup l q := (Outer.Family.lookup l (.second a b) q).trans (congrFun Option.map_id _).symm
  probe _ _ _ := rfl
  close _ _ _ _ _ _ := rfl
  positive := by decide
  fit := by decide
  short := sizes (by decide) (by decide) (fun _ => by change 4 ≤ 5; decide)

def third (a b c : Online.Stamp) : Lane Third.shape (Link.Result
    (F := GF128) (I := Second.schedule.Position) (a := Second.shape) (b := Third.shape)
    (j := Second.schedule.queries) Routes.Closed) where
  query q := ⟨.third a b c,q⟩
  localLog l := Outer.Family.slice l (.third a b c)
  answer _ := Equiv.refl _
  lookup l q := (Outer.Family.lookup l (.third a b c) q).trans (congrFun Option.map_id _).symm
  probe _ _ _ := rfl
  close _ _ _ _ _ _ := rfl
  positive := by decide
  fit := by decide
  short := sizes (by decide) (by decide) (fun n => by simp only [Third.shape]; split <;> decide)

end Lane
end Ironwood.Boundary.Simulator.Flow
