import Boundary.Compression.InnerFlow

/-! Carry the zero-counter answers needed to identify later requests.
A proposed bridge ticket has to reconstruct its family for every table
consistent with the prefix. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Security FieldStream Speculation
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5000

theorem Walk.saved {d : Digest} {sel : Select} {l m : RawLog} {h u : Online.Log} {c a : Codec}
    {b : Block} {t : Ticket b} {z : Online.Oracle t.query}
    (walk : Walk (dispatch d sel) l h c) (prev : Walk (dispatch d sel) m u a)
    (pre : m <+: l) (sub : u <+: h) (names : UniqueAt sel l h b t.query)
    (read : h.lookup t.query = some z) (used : index m b < m.length) :
    u.lookup t.query = some z := by
  obtain ⟨v,short,hit,w,k,r,j,y,o,cut,left,paid,eq,len⟩ :=
    Walk.issued (plan := schedule d sel) walk t.structured read
  obtain ⟨b',fam,first,_⟩ := (schedule d sel).routed paid
  obtain ⟨g,other,val,picked,same⟩ := previous (t := t) paid eq
  obtain rfl := Option.some.inj (other.symm.trans fam)
  obtain rfl := names w j g val ((List.prefix_append ..).trans cut) left picked same
  apply earlier short sub _ hit
  rw [len,Walk.size (plan := schedule d sel) prev]
  have pos : index l g = w.length := by
    obtain ⟨rest,rfl⟩ := cut
    exact index_first first fam
  obtain ⟨rest,rfl⟩ := pre
  rw [stable_index used] at pos
  exact pos ▸ used

namespace Flow

def Trail (g : Context) (cv : Digest) (z : Flow) (P : Channel.Table → Prop) :=
  ∃ ks, At g.domain g.start g.raw g.ideal cv ks z ∧
    Pinned g.domain g.start g.raw g.ideal g.stamp g.pin ks ∧
    ∀ f, (∀ k ∈ ks, f k = g.table k) → P f

variable {g : Context} {cv : Digest} {z : Flow} {b : Block} {P : Channel.Table → Prop}

theorem Live.trail (pos : Live g cv z) : Trail g cv z (fun _ => True) := by
  obtain ⟨ks,here,root⟩ := pos
  exact ⟨ks,here,root,fun _ _ => trivial⟩

theorem Trail.live (pos : Trail g cv z P) : Live g cv z := by
  obtain ⟨ks,here,root,_⟩ := pos
  exact ⟨ks,here,root⟩

private theorem exists_answer {k : Key} {m : RawLog} (mem : k ∈ m.map DriftLab.Entry.input) :
    ∃ y, m.lookup k = some y := by
  induction m with
  | nil => contradiction
  | cons e m ih =>
    by_cases eq : e.input = k
    · subst k
      exact ⟨e.output,by simp [Log.lookup]⟩
    · simp only [List.map_cons,List.mem_cons,Ne.symm eq,false_or] at mem
      simpa [Log.lookup,eq] using ih mem

theorem Prior.agree {d : Digest} {start : Start} {l m : RawLog}
    {h u : Online.Log} {ks : List Key}
    (past : Prior d start l h ks m u)
    {f a : Channel.Table} (fm : Sampling.Consistent f m) (al : Sampling.Consistent a l) :
    ∀ k ∈ ks, f k = a k := by
  intro k mem
  obtain ⟨y,hit⟩ := exists_answer (past.keys.subset mem)
  exact (fm k y hit).symm.trans (al.before past.pre k y hit)

def extend (P : Channel.Table → Prop) (f : Channel.Table) (b : Block) (a : Channel.Table) :=
  P a ∧ Bridge.resume a b = Bridge.resume f b

theorem Trail.draw {pick : ∀ b, Ticket b} {next : ∀ b, Online.Oracle (pick b).query → Flow}
    (pos : Trail g b.1 (.draw pick next) P)
    (zero : g.raw.lookup (key b 0) = some (g.table (key b 0)))
    (names : UniqueAt (select g.start) g.raw g.ideal b (pick b).query)
    {x : Online.Oracle (pick b).query} (hit : g.ideal.lookup (pick b).query = some x) :
    Trail g (Bridge.resume g.table b) (next b x) (extend P g.table b) := by
  obtain ⟨ks,here,root,prior⟩ := pos
  obtain ⟨c,walk⟩ := g.walk
  refine ⟨ks ++ [key b 0],here.draw (b := b) zero ?_,root.extend,?_⟩
  · intro m u past
    obtain ⟨a,prev⟩ := past.walk
    exact walk.saved (t := pick b) prev past.pre past.sub names hit
      (past.used (List.mem_append_right _ (List.mem_singleton_self _)))
  · intro f h
    exact ⟨prior f (fun i hi => h i (List.mem_append_left _ hi)),congrArg Prod.fst
      (h _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩

end Flow
end Ironwood.Boundary.Simulator
