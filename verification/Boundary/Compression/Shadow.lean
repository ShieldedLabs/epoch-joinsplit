import Boundary.Compression.Assignment
import Boundary.Compression.InnerFields

/-! The structured inner slice can be read at every pad without
discarding speculative trials. Each projected label names an actual
distinct raw family, so no earlier entry can shadow it. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab FieldStream Speculation Ironwood.Composition
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

def namesInner (q : Simulator.Request) (b : Block) :=
  ∀ (s : Online.Stamp) (p : Online.EntryPin) (m : Masked), q = ⟨.inner s p,m⟩ →
    ∀ w : Pads, (m.clear w).2 = label b

def Labeled (sel : Select) :=
  ∀ l h b t, sel l h b = some t → namesInner t.query b

variable {d : Security.Digest} {sel : Select} {l : RawLog} {h : Online.Log} {c : Codec}
    {b : Block} {k : Security.Key} {s : Online.Stamp} {p : Online.EntryPin}

theorem names_round {stage : Stage} (z : Round stage) (u : Pads → Round stage) :
    namesInner ⟨.inner s p,Round.hide b z u⟩ b := by
  intro s' p' m eq w
  obtain ⟨rfl,rfl⟩ := Online.Context.inner.inj (congrArg Sigma.fst eq)
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  rfl

theorem Labeled.unique (safe : Labeled sel) {m : Masked} (w : Pads)
    (eq : (m.clear w).2 = label b) : UniqueAt sel l h b ⟨.inner s p,m⟩ := by
  intro _ _ g t _ _ val hit
  exact label_injective ((safe _ _ g t val s p m hit w).symm.trans eq)

theorem labels {o : Offer h c} (safe : Labeled sel) (hit : family k = some b)
    (picked : dispatch d sel l h c k = some o) : namesInner o.query b := by
  rw [dispatch] at picked
  split at picked
  · obtain ⟨g,fam,_,act,entry⟩ := route picked
    obtain rfl := Option.some.inj (fam.symm.trans hit)
    cases act with
    | header => simp [namesInner,pinOffer,offer,pinRequest]
    | trial =>
      intro s p m eq w
      obtain ⟨rfl,rfl⟩ := Online.Context.inner.inj (congrArg Sigma.fst eq)
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
      rfl
    | later np ni _ _ =>
      rcases entry with ⟨s,eq⟩|⟨s,p,a,eq⟩
      · exact False.elim (np s eq)
      · exact False.elim (ni s p a eq)
  cases val : sel l h b with
  | none => simp [hit,val,guard] at picked
  | some t =>
    by_cases first : index l b = l.length
    · by_cases ok : t.ready h
      · simp [hit,first,ok,val,guard,Option.bind] at picked
        obtain ⟨_,rfl⟩ := picked
        exact safe _ _ _ t val
      · simp [hit,first,ok,val,guard] at picked
    · simp [hit,first,guard] at picked

def Aligned (w : Pads) (l : RawLog) (z : Log Draw) :=
  ∀ e ∈ z, (∃ b, index l b < l.length ∧ (e.input.clear w).2 = label b) ∧
    Log.lookup (z.map (Composition.read w)) (e.input.clear w) = some (e.input.read w e.output)

variable {w : Pads} {z : Log Draw} {e : DriftLab.Entry Raw.O}

theorem Aligned.extend (old : Aligned w l z) : Aligned w (l ++ [e]) z := by
  intro a ha
  obtain ⟨⟨b,used,eq⟩,out⟩ := old a ha
  exact ⟨⟨b,by rw [stable_index used,List.length_append]; omega,eq⟩,out⟩

theorem Aligned.add (old : Aligned w l z) {m : Masked}
    (fam : family e.input = some b) (first : index l b = l.length)
    (name : (m.clear w).2 = label b) (a : Draw m) : Aligned w (l ++ [e]) (z ++ [⟨m,a⟩]) := by
  have miss : Log.lookup (z.map (Composition.read w)) (m.clear w) = none := by
    by_contra! bad
    obtain ⟨v,hit⟩ := Option.ne_none_iff_exists'.mp bad
    obtain ⟨j,mem,eq⟩ := List.mem_map.mp (Log.mem_of_lookup hit)
    obtain ⟨g,used,id⟩ := (old j mem).1
    have same : j.input.clear w = m.clear w := congrArg DriftLab.Entry.input eq
    rw [same,name] at id
    obtain rfl := label_injective id
    exact used.ne first
  intro i hi
  rw [List.map_append,Log.lookup_append]
  rcases List.mem_append.mp hi with prev|curr
  · obtain ⟨used,eq⟩ := old.extend (e := e) i prev
    exact ⟨used,by rw [eq]; rfl⟩
  obtain rfl := List.mem_singleton.mp curr
  refine ⟨⟨b,present.mpr ⟨_,List.mem_append_right _ (List.mem_singleton_self _),fam⟩,name⟩,?_⟩
  rw [miss]
  simp [Log.lookup,Composition.read]

theorem Walk.aligned (walk : Walk (dispatch d sel) l h c) (safe : Labeled sel)
    (s : Online.Stamp) (p : Online.EntryPin) (w : Pads) :
    Aligned w l (Outer.Family.slice h (.inner s p)) := by
  induction walk with
  | start => simp [Aligned,Outer.Family.slice]
  | pass _ _ _ _ ih =>
    unfold rawKey
    rw [Outer.Family.other _ _ (by simp)]
    exact ih.extend
  | @assign l h c k o prev _ picked y a ih =>
    obtain ⟨b,key,first,_⟩ := (schedule d sel).routed picked
    have name := labels safe key picked
    unfold rawKey
    rw [Outer.Family.other _ _ (by simp)]
    generalize o.update y k a = value
    generalize o.query = q at name y ⊢
    obtain ⟨j,m⟩ := q
    by_cases eq : j = .inner s p
    · subst j
      rw [Outer.Family.same]
      exact ih.add key first (name s p m rfl w) y
    · rw [Outer.Family.other _ _ eq]
      exact ih.extend

theorem Walk.clear_lookup (walk : Walk (dispatch d sel) l h c) (safe : Labeled sel)
    {m : Masked} {y : Draw m} (seen : h.lookup ⟨.inner s p,m⟩ = some y) (w : Pads) :
    Log.lookup ((Outer.Family.slice h (.inner s p)).map (Composition.read w)) (m.clear w) =
      some (m.read w y) := by
  rw [← Outer.Family.lookup] at seen
  exact (walk.aligned safe s p w _ (Log.mem_of_lookup seen)).2

end Ironwood.Boundary.Simulator
