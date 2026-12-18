import Boundary.Compression.Execution
import Boundary.Compression.Speculation

/-! Online interpreter for one shared compression oracle. A rule gets the
visible history, the private ideal log, the current per-key decoding maps,
and the pending raw key, never its answer. It may allocate one fresh
structured draw. Residual bits are supplied by one actual raw ideal
query at that very key, even on a malformed or abandoned branch. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift Ironwood.Security Ironwood.Online Speculation
open scoped Classical BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

abbrev Codec := Security.Key → Security.Answer → Security.Answer

def identity : Codec := fun _ x => x

def applyTable (c : Codec) (t : Tape) : Tape := fun k => c k (t k)

abbrev Request := Sigma Online.Input
def rawKey (k : Security.Key) : Request := ⟨.raw,k⟩

/-- A proof of this equality may use a uniform table. It is not available
to the online program. In particular each new map must be local to its
own counter's answer. -/
structure Offer (h : Online.Log) (c : Codec) where
  query : Request
  structured : query.1 ≠ .raw
  fresh : h.lookup query = none
  update : Online.Oracle query → Codec
  law : ∀ test : Tape → ℝ,
    (𝔼 a, 𝔼 t : Tape, test (applyTable (update a) t)) =
      𝔼 t : Tape, test (applyTable c t)

abbrev Rule := (l : RawLog) → (h : Online.Log) → (c : Codec) → Security.Key → Option (Offer h c)

variable {X : Type}

def execute (rule : Rule) : Algo Raw.O X → RawLog → Online.Log → Codec →
    Algo Online.Oracle (RawLog × X)
  | .done x,l,_,_ => .done (l,x)
  | .query k next,l,h,c =>
    match l.lookup k with
    | some a => execute rule (next a) l h c
    | none =>
      let emit := fun (u : Online.Log) (d : Codec) =>
        Algo.query (O := Online.Oracle) (rawKey k) fun a =>
          let v := d k a
          execute rule (next v) (l ++ [⟨k,v⟩]) (u ++ [⟨rawKey k,a⟩]) d
      match rule l h c k with
      | none => emit h c
      | some o => .query o.query fun a => emit (h ++ [⟨o.query,a⟩]) (o.update a)

/-- Missing raw coordinates are missing on both sides, regardless of
the content of their replies. -/
def Tracks (l : RawLog) (h : Online.Log) :=
  ∀ k, l.lookup k = none → h.lookup (rawKey k) = none

theorem Tracks.draw {l : RawLog} {h : Online.Log} (ok : Tracks l h)
    {q : Request} (ne : q.1 ≠ .raw) (a : Online.Oracle q) :
    Tracks l (h ++ [⟨q,a⟩]) := by
  intro k miss
  have diff : q ≠ rawKey k := fun eq => ne (congrArg Sigma.fst eq)
  rw [Log.lookup_append,ok k miss]
  simp [Log.lookup,diff]

theorem Tracks.emit {l : RawLog} {h : Online.Log} (ok : Tracks l h)
    (k : Security.Key) (a v : Security.Answer) :
    Tracks (l ++ [⟨k,v⟩]) (h ++ [⟨rawKey k,a⟩]) := by
  intro j miss
  rw [Log.lookup_append] at miss ⊢
  cases old : l.lookup j with
  | some x => rw [old] at miss; contradiction
  | none =>
    have diff : k ≠ j := by
      rintro rfl
      rw [old] at miss
      simp [Log.lookup] at miss
    have other : rawKey k ≠ rawKey j := by simp [rawKey,diff]
    rw [ok _ old]
    simp [Log.lookup,other]

def value (g : Algo Raw.O X) (l : RawLog) (c : Codec) (pay : RawLog × X → ℝ) :=
  𝔼 t : Tape, pay (Drift.Table.play (applyTable c t) g l)

private theorem resample (k : Security.Key) (pay : Tape → ℝ) :
    (𝔼 t, pay t) = 𝔼 a : Security.Answer, 𝔼 t, pay (Function.update t k a) := by
  let f := fun p : Tape × Security.Answer => (Function.update p.1 k p.2,p.1 k)
  have inv : Function.Involutive f := by intro p; simp [f]
  have eq := Fintype.expect_equiv (⟨f,f,inv,inv⟩ : Equiv.Perm (Tape × Security.Answer))
    (fun p => pay (f p).1) (fun p => pay p.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at eq
  simp only [Fintype.expect_const] at eq
  rw [Finset.expect_comm Finset.univ Finset.univ]
  exact eq.symm

theorem fresh_value {k : Security.Key} (next : Security.Answer → Algo Raw.O X)
    (l : RawLog) (c : Codec) (pay : RawLog × X → ℝ) (miss : l.lookup k = none) :
    value (.query k next) l c pay =
      𝔼 a : Security.Answer, value (next (c k a)) (l ++ [⟨k,c k a⟩]) c pay := by
  unfold value
  rw [resample k]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro t _
  rw [Drift.Table.play,miss]
  simp only [applyTable,Function.update_self]
  apply congrArg pay
  apply invisible
  intro j absent
  have ne : j ≠ k := by
    rintro rfl
    rw [Log.lookup_append,miss] at absent
    simp [Log.lookup] at absent
  simp only [applyTable,Function.update_of_ne ne]

theorem evaluate (rule : Rule) (g : Algo Raw.O X) (l : RawLog) (h : Online.Log)
    (c : Codec) (ok : Tracks l h) (pay : RawLog × X → ℝ) :
    (execute rule g l h c).expect h (fun _ => pay) = value g l c pay := by
  induction g generalizing l h c with
  | done x => simp [execute,Algo.expect,value,Drift.Table.play]
  | query k next ih =>
    rw [execute]
    cases seen : l.lookup k with
    | some a => simpa only [value,Drift.Table.play,seen] using ih a l h c ok
    | none =>
      have emit (u : Online.Log) (d : Codec) (track : Tracks l u) :
          (Algo.query (O := Online.Oracle) (rawKey k) fun a =>
            execute rule (next (d k a)) (l ++ [⟨k,d k a⟩]) (u ++ [⟨rawKey k,a⟩]) d).expect u
              (fun _ => pay) = value (.query k next) l d pay := by
        rw [Algo.expect,track k seen,fresh_value next l d pay seen]
        apply Finset.expect_congr rfl
        intro a _
        exact ih _ _ _ _ (track.emit k a _)
      cases rule l h c k with
      | none => exact emit h c ok
      | some o =>
        rw [Algo.expect,o.fresh]
        refine Eq.trans ?_ (o.law fun t => pay (Drift.Table.play t (.query k next) l))
        apply Finset.expect_congr rfl
        intro a _
        exact emit _ _ (ok.draw o.structured a)

theorem law (rule : Rule) (g : Algo Raw.O X) (pay : RawLog × X → ℝ) :
    (execute rule g [] [] identity).expect [] (fun _ => pay) =
      g.expect [] (fun l x => pay (l,x)) := by
  rw [evaluate rule g _ _ _ (by simp [Tracks,Log.lookup]),Drift.Table.law]
  unfold value
  apply Finset.expect_congr (by ext; simp)
  intro t _
  rfl

end Ironwood.Boundary.Simulator
