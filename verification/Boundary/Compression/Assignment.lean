import Boundary.Compression.Dispatch

/-! A unique ideal name forces freshness at the first occurrence of
its family. All observed raw replies then agree with a single assignment,
without adding an unread key to the visible log. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Security FieldStream Speculation
open scoped Classical
set_option maxHeartbeats 900000

variable {d : Digest} {select : Select} {l m : RawLog} {h u : Online.Log}
    {c : Codec} {b : Block} {t : Ticket b}

def UniqueAt (select : Select) (l : RawLog) (h : Online.Log) (b : Block) (q : Request) :=
  ∀ (m : RawLog) (u : Online.Log) (g : Block) (w : Ticket g),
    m <+: l → u <+: h → select m u g = some w → w.query = q → g = b

theorem entry_only {k : Key} {o : Offer h c} (picked : entryRule d l h c k = some o)
    (t : Ticket b) : o.query ≠ t.query := by
  obtain ⟨_,_,_,_,⟨s,eq⟩ | ⟨s,p,b,eq⟩⟩ := route picked
  · rw [eq]; exact (t.noPin s).symm
  · rw [eq]; exact (t.noInitial s p b).symm

theorem previous {k : Key} {o : Offer h c} (picked : dispatch d select l h c k = some o)
    (eq : o.query = t.query) :
    ∃ g, family k = some g ∧ ∃ w : Ticket g, select l h g = some w ∧ w.query = t.query := by
  rw [dispatch] at picked
  split at picked
  · exact False.elim (entry_only picked t eq)
  cases hit : family k with
  | none => simp [hit] at picked
  | some g =>
    cases val : select l h g with
    | none => simp [hit,val,guard] at picked
    | some w =>
      by_cases first : index l g = l.length
      · by_cases ok : w.ready h
        · simp [hit,first,ok,val,guard,Option.bind] at picked
          obtain ⟨_,rfl⟩ := picked
          exact ⟨g,rfl,w,val,eq⟩
        · simp [hit,first,ok,val,guard] at picked
      · simp [hit,first,guard] at picked

theorem Walk.free (walk : Walk (dispatch d select) m u c)
    (names : UniqueAt select l h b t.query) (pre : m <+: l) (sub : u <+: h)
    (unused : ∀ e ∈ m, family e.input ≠ some b) : u.lookup t.query = none := by
  have ne (k : Key) : rawKey k ≠ t.query := fun eq => t.structured (congrArg Sigma.fst eq.symm)
  induction walk with
  | start => rfl
  | pass prev _ _ _ ih =>
    exact miss_snoc (ih ((List.prefix_append ..).trans pre) ((List.prefix_append ..).trans sub)
      fun e mem => unused e (List.mem_append_left _ mem)) (ne _)
  | @assign m u c k o prev _ picked y a ih =>
    have pm := (List.prefix_append ..).trans pre
    have pu := (List.prefix_append ..).trans ((List.prefix_append ..).trans sub)
    refine miss_snoc (miss_snoc (ih pm pu fun e mem => unused e (List.mem_append_left _ mem)) ?_) (ne _)
    intro eq
    obtain ⟨g,hit,w,val,same⟩ := previous (t := t) picked eq
    obtain rfl := names m u g w pm pu val same
    exact unused _ (List.mem_append_right _ (List.mem_singleton_self _)) hit

def Recognized (d : Digest) (select : Select) (l : RawLog) (h : Online.Log)
    (b : Block) (t : Ticket b) :=
  ∀ (m : RawLog) (e : DriftLab.Entry Raw.O) (rest : RawLog) (u : Online.Log) (a : Codec),
    l = m ++ [e] ++ rest → Walk (dispatch d select) m u a → family e.input = some b →
    index m b = m.length → u <+: h →
    4 < (ancestry m e.input.1).2.length ∧ select m u b = some t ∧ t.ready u

theorem Walk.assigned (walk : Walk (dispatch d select) l h c)
    (names : UniqueAt select l h b t.query) (hit : Recognized d select l h b t)
    (used : index l b < l.length) :
    ∃ y, h.lookup t.query = some y ∧ ∀ k, family k = some b → c k = t.encode y k := by
  change Walk (schedule d select).rule l h c at walk
  obtain ⟨m,e,w,u,a,eq,prev,key,first,pre,stored⟩ := walk.first used
  obtain ⟨late,chosen,ok⟩ := hit m e w u a eq prev key first pre
  have cut : m <+: l := ⟨[e] ++ w, by simp [eq]⟩
  have miss := Walk.free (t := t) (d := d) prev names cut pre (absent.mp first)
  have paid : dispatch d select m u a e.input = some (t.pay a miss) := by
    simp [dispatch,not_le.mpr late,key,first,chosen,guard,ok,Option.bind,miss]
  obtain ⟨y,read,same⟩ := stored _ paid
  refine ⟨y,read,?_⟩
  intro k hk
  have clear := prev.clear (k := k) fun j mem _ => by rw [hk]; exact absent.mp first j mem
  rw [same k hk]
  change a k ∘ t.encode y k = _
  rw [clear,Function.id_comp]

end Ironwood.Boundary.Simulator
