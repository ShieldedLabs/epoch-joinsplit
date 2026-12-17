import Boundary.Compression.OuterRoute
import Boundary.Compression.PositionWalk

/-! Replaying a position draw only needs the actual queried prefix.
The injection and auxiliary tape remain in the analysis. Only the
set of positions and the committed CV are passed to the verifier. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Speculation PositionSwap Verifier.Query Outer.Link
open scoped Classical
set_option maxHeartbeats 870000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 6100

structure Positions (bits k : ℕ) where
  input : Block → Simulator.Request
  named : ∀ b, nameOf (input b) = direct (label b)
  iso : ∀ b, Online.Oracle (input b) ≃ Reservation (Candidate bits) k
  width : bits ≤ 64

namespace Positions
variable {bits k : ℕ} (a : Positions bits k) (b : Block)

theorem bound : nameOf (a.input b) ≠ .free := by simp [a.named,direct]

theorem structured : (a.input b).1 ≠ .raw := by
  have h := a.bound b
  generalize a.input b = q at *
  rcases q with ⟨j,x⟩
  intro r
  change j = _ at r
  subst j
  exact h rfl

theorem later (s : Online.Stamp) (p : Online.EntryPin) :
    ¬ ((a.input b).1 = .inner s p ∨ (a.input b).1 = .bridge s p) := by
  have h := a.bound b
  generalize a.input b = q at *
  rcases q with ⟨j,x⟩
  intro eq
  rcases eq with r | r <;> change j = _ at r <;> subst j <;> exact h rfl

variable [Nonempty (Fin k ↪ Candidate bits)]

def ticket := PositionSwap.ticket a.width b (a.input b) (a.structured b)
  (fun _ eq => a.bound b (by rw [eq]; rfl))
  (fun _ _ _ eq => a.bound b (by rw [eq]; rfl)) (a.iso b)

def ask (next : Block → Sample (Candidate bits) k → Flow) :=
  Flow.draw (fun b => a.ticket b) fun d y => next d (reveal (a.iso d y))

theorem seen {g : Context} {m : RawLog} {calls : List Security.Key}
    {next : Block → Sample (Candidate bits) k → Flow}
    (pos : Live g b.1 (a.ask next))
    (ok : Sampling.Consistent g.table m)
    (cut : Channel.log g.table m (calls ++ Channel.positionKeys g.table a.width k b) <+: g.raw) :
    ∃ y, g.ideal.lookup (a.input b) = some y ∧
      observed a.width g.table b (a.iso b y) (Entry.table (Raw.history (Online.raw g.ideal))) ∧
      Live g (Bridge.resume g.table b) (next b (reveal (a.iso b y))) := by
  obtain ⟨c,walk⟩ := g.walk
  have name (f : Channel.Table) : (nameOf (a.input b)).matches f b := by
    rw [a.named,direct_matches]
  have names := unique_outer (h := g.ideal) g.start g.consistent (a.bound b) (name _)
  have hit : Recognized g.domain (select g.start) g.raw g.ideal b (a.ticket b) := by
    obtain ⟨ks,here,pin⟩ := pos
    apply here.recognized g.good rfl
    intro m u past
    refine ⟨⟨?_,?_,fun f _ => name f⟩,fun s p eq => False.elim (a.later b s p eq)⟩
    · exact fun s p _ eq => False.elim (a.later b s p (.inl (congrArg Sigma.fst eq)))
    · exact fun s p _ eq => False.elim (a.later b s p (.inr (congrArg Sigma.fst eq)))
  obtain ⟨y,look,agree⟩ := PositionSwap.assigned a.width b _ _ _ _ (a.iso b) walk names hit ok cut
  have zero : g.raw.lookup (key b 0) = some (g.table (key b 0)) := by
    obtain ⟨t,h⟩ := cut
    rw [← h,Log.lookup_append,Channel.logged _ ok (k := key b 0)
      (cs := calls ++ Channel.positionKeys g.table a.width k b) (List.mem_append_right _
        (List.mem_map.mpr ⟨0,List.mem_range.mpr (Verifier.Query.range _ _ _).1,rfl⟩))]
    rfl
  unfold ask at pos
  exact ⟨y,look,agree,(pos.trail.draw zero names look).live⟩

theorem success {g : Context} {m : RawLog} {calls : List Security.Key}
    {next : Block → Sample (Candidate bits) k → Flow} {d : Digest} {positions : Finset (Candidate bits)}
    (pos : Live g b.1 (a.ask next))
    (ok : Sampling.Consistent g.table m)
    (cut : Channel.log g.table m (calls ++ Channel.positionKeys g.table a.width k b) <+: g.raw)
    (pass : Verifier.Query.draw a.width k ((Counters.group g.table).1 b) = some (d,positions)) :
    ∃ y, g.ideal.lookup (a.input b) = some y ∧
      let z := reveal (a.iso b y)
      z.1 = 0 ∧ positions = Finset.univ.map z.2 ∧ Live g d (next b z) := by
  obtain ⟨y,look,agree,after⟩ := a.seen b pos ok cut
  obtain ⟨tag,_,set⟩ := PositionSwap.success _ agree pass
  have cv : d = Bridge.resume g.table b := by
    unfold Verifier.Query.draw at pass
    split at pass
    · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp pass
      exact (congrArg Prod.fst eq).symm
    · contradiction
  exact ⟨y,look,tag,set,cv.symm ▸ after⟩

end Positions
end Ironwood.Boundary.Simulator.Flow
