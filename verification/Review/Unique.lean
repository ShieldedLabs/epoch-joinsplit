import Review.Folds
import Review.Fresh

/-! Nonce search can issue many more queries than verification. Along each
path the sender consumes a fresh key per trial. Only the winning key is
needed for verification, but all replies stay observable on the log. -/
noncomputable section
namespace Review.Sender
open DriftLab Ironwood Outer Inner Online Binary Folding Ironwood.Boundary Check
open Review.OuterProof
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

section
variable {Q A B I : Type} {O : Q → Type}

/-- Each query consumes its key on all continuations. -/
def unique (free : Q → Prop) : Algo O A → Prop
  | .done _ => True
  | .query k f => free k ∧ ∀ y, unique (fun i => free i ∧ i ≠ k) (f y)

theorem finish (p : Check O A) (free : Q → Prop)
    (ok : unique free p.run) (f : A → B) :
    unique free (p >>= fun a => pure (f a)).run := by
  change unique free (p.run.bind _)
  generalize p.run = a at *
  induction a generalizing free with
  | done a => cases a <;> trivial
  | query k f ih => exact ⟨ok.1,fun y => ih y _ (ok.2 y)⟩

private theorem trials {m : ℕ} [NeZero m] {Z : Type}
    (key : I → Q) (decode : ∀ i, O (key i) ≃ Fin m × Z)
    (ids : List I) (f : I × Z → Check O A) (free : Q → Prop)
    (distinct : (ids.map key).Nodup) (ready : ∀ i ∈ ids, free (key i))
    (tail : ∀ available : Q → Prop,
      (∀ k, free k → k ∉ ids.map key → available k) →
      ∀ z, unique available (f z).run) :
    unique free (Search.find key decode ids >>= f).run := by
  induction ids generalizing free with
  | nil => trivial
  | cons i ids ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    refine ⟨ready i List.mem_cons_self,fun y => ?_⟩
    dsimp only
    split
    · apply tail
      intro k hk new
      exact ⟨hk,fun eq => new (by simp [eq])⟩
    · refine ih _ distinct.2 (fun j mem => ⟨ready j (List.mem_cons_of_mem _ mem),
        fun eq => distinct.1 (List.mem_map.mpr ⟨j,mem,eq⟩)⟩) ?_
      intro available keep
      apply tail
      intro k hk new
      simp only [List.map_cons,List.mem_cons,not_or] at new
      exact keep _ ⟨hk,new.1⟩ new.2
end

theorem uniqueRounds {D : Type} (O : D → Type) {s : Shape} {n : ℕ}
    (ids : List (Nonce s)) (distinct : ids.Nodup)
    (x : State GF128 s n) (t : Table GF128 s.m n)
    (free : Outer.Key GF128 s D → Prop)
    (ready : ∀ k i, level k = some i → i < n → free k) :
    unique free (rounds O ids n x t).run := by
  induction n generalizing free with
  | zero => trivial
  | succ n ih =>
    rw [rounds]
    refine ⟨ready _ n rfl (by omega),fun p => ?_⟩
    let a := (Wire.header x t).packet
    let e := answer p t
    apply trials (closeKey x a p e) (O := Outer.Answer GF128 s O)
      (m := 2^s.workBits) (fun _ => Equiv.refl (Coins GF128 s n))
      ids _ _ (distinct.map (distinctClose x a p e))
    · intro i _
      exact ⟨ready _ n rfl (by omega),nofun⟩
    · rintro available keep ⟨i,u,w⟩
      apply finish
      apply ih
      intro k j eq lt
      apply keep
      · refine ⟨ready _ _ eq (by omega),?_⟩
        rintro rfl
        simp [level] at eq
        omega
      · intro mem
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
        simp [closeKey,level] at eq
        omega

/-- The replacement retains the complete shared log, including failed
nonces. Raw compression is outside the selected structured context. -/
theorem draws {A : Type} (c : Context) (structured : branch c ≠ none)
    (p : Algo (Online.Reply c) A) (h : Online.Log)
    (free : Online.Input c → Prop) (ok : unique free p)
    (fresh : ∀ i, free i → h.lookup ⟨c,i⟩ = none)
    (pay : Online.Log → A → ℝ) :
    (scope c p).expect h pay = independent (scope c p) h pay := by
  induction p generalizing h free with
  | done => rfl
  | query i f ih =>
    obtain ⟨hit,tail⟩ := ok
    rw [scope,Algo.expect,independent,ite_eq_right structured,fresh _ hit]
    apply Finset.expect_congr rfl
    intro y _
    refine ih y _ _ (tail y) ?_
    intro k available
    rw [DriftLab.Log.lookup_append,fresh k available.1]
    have ne : (⟨c,i⟩ : Request) ≠ ⟨c,k⟩ := by simpa using Ne.symm available.2
    simp [DriftLab.Log.lookup,ne]

end Review.Sender
