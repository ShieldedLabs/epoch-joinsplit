import RankFree.Send

/-! The basis is fixed before commitment, so the root can depend on the
trial identifier. Count prior identifiers directly, irrespective of roots.
The observer sees the whole log, including unsuccessful searches. -/
noncomputable section
namespace Review.LinkShear.Honest
open DriftLab Folding Ironwood Boundary Check Online Outer Inner
open OuterProof (Request once stageBind branch rawBind returnMap pureOnce replaceOnce
  FirstTree Tree FirstResult Trials independent average boundedDraws commit)
open Sender (unique trials TableAt Stage EndOracle Split)
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 900000

section
variable (ids : List Link.Trial) (distinct : ids.Nodup)
include distinct

theorem uniqueNext {s : Schedule} {b : Shape} (code : RS.Code s F) (bits : ℕ) (layout : Split s b) (u : TableAt s)
    (tree : Tree s.logN) (r : Stage s) (nonces : List (Nonce b)) (ok : nonces.Nodup) :
    unique (fun _ => True) (next code bits layout u tree r ids nonces).run := by
  unfold next
  refine ⟨trivial,fun points => ?_⟩
  apply guardOnce
  let pin : Link.Context GF128 s.shape b :=
    (r.exit,⟨points,fun i => Binary.eval (points i) (layout r.column)⟩)
  apply trials (O := transition s b) (fun k => .outside (.positions pin k))
    (m := 2^queryBits) (fun _ => Equiv.refl (Link.Reservation s.Position s.queries)) ids
  · exact distinct.map (by intro i j e; cases e; rfl)
  · exact fun _ _ => ⟨trivial,nofun⟩
  rintro avail keep ⟨i,pos,tape⟩
  let z : Link.Opened GF128 s.Position s.shape b s.queries := ⟨pin,i.1,0,pos⟩
  apply trials (O := transition s b) (fun k => .outside (.weights z k))
    (m := 2^13) (fun _ => Equiv.refl (Link.Mix z)) ids
  · exact distinct.map (by intro i j e; cases e; rfl)
  · intro j _
    apply keep (.outside (.weights z j)) ⟨trivial,nofun⟩
    intro hit
    obtain ⟨_,_,e⟩ := List.mem_map.mp hit
    cases e
  rintro left preserve ⟨j,w⟩
  apply Sender.finish
  apply LinkShear.uniqueRounds _ bits nonces ok
  intro k n eq _
  apply preserve
  · apply keep
    · refine ⟨trivial,?_⟩
      rintro rfl
      cases eq
    · intro hit
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
      cases eq
  · intro hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    cases eq

theorem uniqueTerminal (u : TableAt Third.schedule) (tree : Tree Third.schedule.logN)
    (r : Stage Third.schedule) :
    unique (fun _ => True) (terminal u tree r ids).run := by
  unfold terminal
  apply trials (O := EndOracle) (fun i => .inl (r.exit,(Terminal.split r.column).2,i))
    (m := 2^queryBits) (fun _ => Equiv.refl (Link.Reservation Third.schedule.Position
      Third.schedule.queries)) ids
  · exact distinct.map (by intro i j e; cases e; rfl)
  · exact fun _ _ => trivial
  · rintro _ _ ⟨_,_,_⟩
    trivial

end

variable (ids : Trials) (ok : ids.Distinct) (w : Composition.Word)
    (claim : Stamp → EntryPin → Boundary.Claim)

attribute [local irreducible] once Tree.build
include ok
theorem laterOnce (tree : FirstTree) (a : Stamp) (r : FirstResult)
    {free : Request → Prop}
    (next : ∀ b i, free ⟨.second a b,i⟩)
    (third : ∀ b c i, free ⟨.third a b c,i⟩)
    (endKey : ∀ b c i, free ⟨.terminal a b c,i⟩) :
    once free (later ids w tree a r).run := by
  dsimp only [later,commit]
  refine rawBind _ _ _ ?_
  intro middle
  refine stageBind _ _ _ _ ?_ ?_ ?_ ?_
  · exact nofun
  · exact next _
  · exact uniqueNext _ ok.2.2.2 _ _ _ _ _ _ _ ok.2.1
  intro y
  refine rawBind _ _ _ ?_
  intro last
  refine stageBind _ _ _ _ ?_ ?_ ?_ ?_
  · exact nofun
  · exact fun i => ⟨third _ _ i,nofun⟩
  · exact uniqueNext _ ok.2.2.2 _ _ _ _ _ _ _ ok.2.2.1
  intro z
  refine stageBind _ _ _ _ ?_ ?_ ?_ ?_
  · exact nofun
  · exact fun i => ⟨⟨endKey _ _ i,nofun⟩,nofun⟩
  · exact uniqueTerminal _ ok.2.2.2 _ _ _
  intro _
  exact pureOnce _ _

def tag (k : Request) := (branch k.1).map Stamp.state

theorem attemptOnce (x : Security.Public) (d : Digest) :
    once (fun k => tag k = some d) (attempt ids w claim x d).run := by
  dsimp only [attempt,firstTree,commit,send]
  apply rawBind
  intro tree
  refine stageBind _ _ _ _ (by exact nofun) (fun _ => rfl) ?_ ?_
  · refine ⟨trivial,fun points => ?_⟩
    apply guardOnce
    apply Sender.finish
    apply LinkShear.uniqueRounds _ _ _ ok.1
    rintro _ _ eq _
    refine ⟨trivial,?_⟩
    rintro rfl
    cases eq
  · intro r
    apply returnMap
    apply laterOnce ids ok w <;> intros <;> exact ⟨rfl,nofun⟩

private def usedTag {U : Type} (key : Request → Option U) (h : Online.Log) (d : U) :=
  some d ∈ (h.map fun e => key e.input).toFinset

omit ok in
private theorem recorded {U : Type} (key : Request → Option U) (h : Online.Log)
    (d : U) (e : _) (mem : e ∈ h) (hit : key e.input = some d) : usedTag key h d :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,mem,hit⟩)

omit ok in
private theorem tagChance {U : Type} [Fintype U] (key : Request → Option U) (h : Online.Log) :
    DriftLab.Coding.chance (usedTag key h) ≤
      (h.length : ℝ) / Fintype.card U := by
  let seen := (h.map fun e => key e.input).toFinset
  let bad := usedTag key h
  have size : (Finset.univ.filter bad).card ≤ h.length := by
    apply le_trans (b := seen.card) _ (List.toFinset_card_le _ |>.trans (by simp))
    apply Finset.card_le_card_of_injOn some
    · intro d hd
      change d ∈ Finset.univ.filter bad at hd
      exact (Finset.mem_filter.mp hd).2
    · exact fun _ _ _ _ eq => Option.some.inj eq
  rw [DriftLab.Coding.chance_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)

omit ok in
theorem freshBound {A : Type} (p : Digest → Algo Online.Oracle A)
    (uniqueKeys : ∀ d, once (fun k => tag k = some d) (p d))
    (h : Online.Log) (pay : Digest → Online.Log → A → ℝ)
    (bounded : ∀ d l y, pay d l y ∈ Set.Icc 0 1) :
    |(𝔼 d, (p d).expect h (pay d)) - (𝔼 d, independent (p d) h (pay d))| ≤
      (h.length : ℝ) / 2^256 := by
  have hit := tagChance tag h
  rw [FiatShamir.Blake3.stateSize,Nat.cast_pow,Nat.cast_ofNat] at hit
  refine le_trans ?_ hit
  unfold DriftLab.Coding.chance
  apply average
  intro d
  by_cases old : usedTag tag h d
  · rw [ite_eq_left old,abs_sub_le_iff]
    obtain ⟨u,v⟩ := boundedDraws (p d) h _ (bounded d)
    exact ⟨(sub_le_self _ v.1).trans u.2,(sub_le_self _ u.1).trans v.2⟩
  rw [ite_eq_right old,replaceOnce _ _ _ (uniqueKeys d),sub_self,abs_zero]
  intro k used _
  cases e : h.lookup k with
  | none => rfl
  | some y => exact (old (recorded tag h d _ (DriftLab.Log.mem_of_lookup e) used)).elim

theorem draws (x : Security.Public) (h : Online.Log)
    (pay : Digest → Online.Log → Option (OuterProof.Statement × OuterProof.Proof) → ℝ)
    (bounded : ∀ d l y, pay d l y ∈ Set.Icc 0 1) :
    |(𝔼 d, (prove ids w claim x d).run.expect h (pay d)) -
     (𝔼 d, independent (prove ids w claim x d).run h (pay d))| ≤
      (h.length : ℝ) / 2^256 := by
  apply freshBound _ _ h pay bounded
  intro d
  exact returnMap _ _ _ (attemptOnce ids ok w claim x d)

end Review.LinkShear.Honest
