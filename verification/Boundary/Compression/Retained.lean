import Boundary.Compression.InnerSequence

/-! An ideal answer is present at every cut after its first raw key,
even if none of the other counters has been requested at that cut. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Security FieldStream Speculation
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

variable {d : Digest} {plan : Schedule d} {sel : Select} {l m : RawLog} {h u : Online.Log}
    {c a : Codec} {q : Request} {y : Online.Oracle q} {b : Block}

theorem Walk.issued (walk : Walk plan.rule l h c) (structured : q.1 ≠ .raw)
    (read : h.lookup q = some y) :
    ∃ (v : Online.Log), v <+: h ∧ v.lookup q = some y ∧
    ∃ (m : RawLog) (k : Key) (r : Answer) (u : Online.Log) (a : Codec) (o : Offer u a),
      m ++ [⟨k,r⟩] <+: l ∧ u <+: h ∧ plan.rule m u a k = some o ∧ o.query = q ∧
      (Online.raw v).length = m.length := by
  have raw (k : Key) : rawKey k ≠ q := fun eq => structured (congrArg Sigma.fst eq.symm)
  induction walk with
  | start => contradiction
  | @pass l h c k prev _ _ z ih =>
    rw [Log.lookup_append] at read
    simp [Log.lookup,raw k] at read
    obtain ⟨v,sub,hit,m,j,r,u,a,o,pre,left,paid,eq,len⟩ := ih read
    exact ⟨v,sub.trans (List.prefix_append ..),hit,m,j,r,u,a,o,
      pre.trans (List.prefix_append ..),left.trans (List.prefix_append ..),paid,eq,len⟩
  | @assign l h c k o prev _ picked z r ih =>
    have pre : h <+: h ++ [⟨o.query,z⟩] ++ [⟨rawKey k,r⟩] := ⟨_,(List.append_assoc ..).symm⟩
    rw [Log.lookup_append] at read
    have short : Log.lookup (h ++ [⟨o.query,z⟩]) q = some y := by
      simpa [Log.lookup,raw k] using read
    by_cases eq : o.query = q
    · refine ⟨_,List.prefix_append ..,short,l,k,_,h,c,o,List.prefix_refl _,pre,picked,eq,?_⟩
      rw [Online.raw,Outer.Family.other h z o.structured]
      exact prev.size
    rw [Log.lookup_append] at short
    have old : h.lookup q = some y := by simpa [Log.lookup,eq] using short
    obtain ⟨v,sub,hit,m,j,w,u,a,g,left,right,paid,same,len⟩ := ih old
    exact ⟨v,sub.trans pre,hit,m,j,w,u,a,g,left.trans (List.prefix_append ..),
      right.trans pre,paid,same,len⟩

theorem earlier {v : Online.Log} (short : v <+: h) (sub : u <+: h)
    (less : (Online.raw v).length < (Online.raw u).length)
    (read : v.lookup q = some y) : u.lookup q = some y := by
  rcases List.prefix_or_prefix_of_prefix short sub with ⟨t,rfl⟩|later
  · rw [Log.lookup_append,read]
    rfl
  · exact False.elim (less.not_ge (later.filterMap _).length_le)

theorem Walk.retained (walk : Walk (dispatch d sel) l h c) (safe : Labeled sel)
    (prev : Walk (dispatch d sel) m u a) (sub : u <+: h) (pre : m <+: l)
    {s : Online.Stamp} {p : Online.EntryPin} {j : Composition.Masked} {z : Composition.Draw j}
    (read : h.lookup ⟨.inner s p,j⟩ = some z)
    (name : (j.clear zeroPads).2 = label b)
    (used : index m b < m.length) : u.lookup ⟨.inner s p,j⟩ = some z := by
  obtain ⟨v,short,hit,w,k,r,g,t,o,cut,_,paid,eq,len⟩ :=
    Walk.issued (plan := schedule d sel) walk (by simp) read
  obtain ⟨b',fam,first,_⟩ := (schedule d sel).routed paid
  have fixed := labels safe fam paid s p j eq zeroPads
  obtain rfl := label_injective (fixed.symm.trans name)
  apply earlier short sub _ hit
  rw [len,Walk.size (plan := schedule d sel) prev]
  have same : index l b' = w.length := by
    obtain ⟨rest,rfl⟩ := cut
    exact index_first first fam
  obtain ⟨rest,rfl⟩ := pre
  rw [stable_index used] at same
  exact same ▸ used

end Ironwood.Boundary.Simulator
