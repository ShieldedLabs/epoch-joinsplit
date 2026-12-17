import Boundary.Compression.Flow

/-! The invariant of a selector state holds at *every* earlier pair of
logs containing the CV chain. The first occurrence of the next family
is one such cut, even if that occurrence was a continuation counter. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Speculation
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

abbrev follow (d : Digest) (start : Start) := dispatch d (select start)

structure Prior (d : Digest) (start : Start) (l : RawLog) (h : Online.Log)
    (ks : List Key) (m : RawLog) (u : Online.Log) : Prop where
  walk : ∃ a, Walk (follow d start) m u a
  pre : m <+: l
  sub : u <+: h
  keys : ks.Sublist (m.map DriftLab.Entry.input)

structure At (d : Digest) (start : Start) (l : RawLog) (h : Online.Log)
    (cv : Digest) (ks : List Key) (z : Flow) : Prop where
  path : Path d l cv ks
  late : 5 ≤ ks.length
  state : ∀ m u, Prior d start l h ks m u → run start m u ks = z

variable {d cv : Digest} {start : Start} {l m : RawLog} {h u : Online.Log}
    {ks : List Key} {z : Flow} {k : Key} {b : Block} {r : Answer} {t : Ticket b}

theorem Prior.weaken {js : List Key} (past : Prior d start l h ks m u) (sub : js.Sublist ks) :
    Prior d start l h js m u := {past with keys := sub.trans past.keys}

theorem Prior.used (past : Prior d start l h ks m u) (mem : key b 0 ∈ ks) :
    index m b < m.length := by
  obtain ⟨e,used,hit⟩ := List.mem_map.mp (past.keys.subset mem)
  exact present.mpr ⟨e,used,by rw [hit,family_key]⟩

theorem At.recognized (pos : At d start l h b.1 ks z)
    (good : ¬Entry.Bad d l) (now : current b z = some t)
    (ready : ∀ m u, Prior d start l h ks m u → allowed m b t.query ∧ t.ready u) :
    Recognized d (select start) l h b t := by
  intro m e rest u a eq prev hit _ sub
  subst l
  have path := pos.path
  have cv : e.input.1 = b.1 := congrArg Prod.fst (block_of hit)
  rw [← cv] at path
  obtain ⟨chain,keys⟩ := path.before good
  have past : Prior d start (m ++ [e] ++ rest) h ks m u :=
    ⟨⟨a,prev⟩,⟨[e] ++ rest,by simp⟩,sub,keys⟩
  obtain ⟨guard,paid⟩ := ready m u past
  refine ⟨by rw [chain]; exact pos.late,?_,paid⟩
  rw [cv] at chain
  simp [select,chain,pos.state m u past,now,guard]

theorem At.more (pos : At d start l h k.1 ks z) (read : l.lookup k = some r)
    {y : Flow} (next : ∀ m u, Prior d start l h (ks ++ [k]) m u → resume u z k = y) :
    At d start l h r.1 (ks ++ [k]) y := by
  refine ⟨.step pos.path read,by simpa using Nat.le_succ_of_le pos.late,?_⟩
  intro m u past
  rw [snoc _ _ _ pos.late,pos.state m u (past.weaken (List.sublist_append_left ..))]
  exact next m u past

theorem At.absorb {next : Key → Flow} (pos : At d start l h k.1 ks (.absorb next))
    (read : l.lookup k = some r) :
    At d start l h r.1 (ks ++ [k]) (next k) := pos.more read (fun _ _ _ => rfl)

theorem At.draw {pick : ∀ b, Ticket b} {next : ∀ b, Online.Oracle (pick b).query → Flow}
    (pos : At d start l h b.1 ks (.draw pick next))
    (read : l.lookup (key b 0) = some r) {x : Online.Oracle (pick b).query}
    (seen : ∀ m u, Prior d start l h (ks ++ [key b 0]) m u →
      u.lookup (pick b).query = some x) :
    At d start l h r.1 (ks ++ [key b 0]) (next b x) := by
  apply At.more (k := key b 0) pos read
  intro m u past
  simp only [resume]
  erw [seen m u past]
  rfl

end Ironwood.Boundary.Simulator.Flow
