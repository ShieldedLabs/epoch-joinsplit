import Review.Outer

/-! For a fresh first stamp, replace just the typed challenges
by independent draws. Record the draws on the same log so a subsequent
observer can repeat any query. Raw compression always uses the shared oracle. -/
noncomputable section
namespace Review.OuterProof
open Ironwood Boundary Outer Outer.Family Online DriftLab Check
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 5000

abbrev Request := Sigma Online.Input

/-- The branch of a structured query. Raw compression has no branch. -/
def branch : Online.Context → Option Stamp
  | .raw => none
  | .inner a _ | .bridge a _ | .first a | .second a _ | .third a _ _ | .terminal a _ _ => some a

def Fresh (h : Online.Log) (a : Stamp) := ∀ e ∈ h, branch e.input.1 ≠ some a

variable {A B : Type}

/-- Sample every structured challenge independently, even if the caller
would repeat a key. Log the answer for subsequent oracle observers. -/
def independent (p : Algo Online.Oracle A) (h : Online.Log) (pay : Online.Log → A → ℝ) : ℝ :=
  match p with
  | .done x => pay h x
  | .query k f =>
    let draw := 𝔼 x : Online.Oracle k, independent (f x) (h ++ [⟨k,x⟩]) pay
    if branch k.1 = none then
      match h.lookup k with
      | some x => independent (f x) h pay
      | none => draw
    else draw

-- Count the structured queries remaining, including the current query.
private def stage {q : Folding.Shape} {D : Type} (tail : ℕ) (outside : D → ℕ) :
    Outer.Key Inner.GF128 q D → ℕ
  | .entry => tail + 2*q.depth + 1
  | .probes (n := n) .. => tail + 2*n + 2
  | .close (n := n) .. => tail + 2*n + 1
  | .outside d => outside d

private def between {I D : Type} {s t : Folding.Shape} {j : ℕ} (tail : ℕ) :
    Outer.Key Inner.GF128 t (Link.Query Inner.GF128 I D s t j) → ℕ
  | .entry => tail + 2*t.depth + 3
  | .outside (.positions ..) => tail + 2*t.depth + 2
  | .outside (.weights ..) => tail + 2*t.depth + 1
  | k => stage tail (fun _ => 0) k

-- After the second stage, the third stage has an entry, two link
-- queries and two queries per fold, followed by one terminal query.
private def left := 1 + 2*Third.shape.depth + 3
private def start := left + 2*Second.shape.depth + 3

private def remaining : Request → ℕ
  | ⟨.first _,k⟩ => stage start Empty.elim k
  | ⟨.second ..,k⟩ => between left k
  | ⟨.third ..,k⟩ => between 1 k
  | ⟨.terminal ..,_⟩ => 1
  | _ => 0

private def next (a : Stamp) (k : Request) (n : ℕ) : Option ℕ :=
  if branch k.1 = none then some n
  else if branch k.1 = some a ∧ remaining k = n ∧ 0 < n then some (n-1) else none

private def follows {Q : Type} {O : Q → Type} (step : Q → ℕ → Option ℕ)
    (p : Algo O A) (n : ℕ) (post : A → ℕ → Prop) : Prop :=
  match p with
  | .done x => post x n
  | .query k f => ∃ m, step k n = some m ∧ ∀ x, follows step (f x) m post

private def Clear (h : Online.Log) (a : Stamp) (n : ℕ) :=
  ∀ e ∈ h, branch e.input.1 = some a → n < remaining e.input

private theorem replace (a : Stamp) (p : Algo Online.Oracle A) (pay : Online.Log → A → ℝ)
    (h : Online.Log) (n : ℕ) (clear : Clear h a n) (post : A → ℕ → Prop)
    (ok : follows (next a) p n post) :
    p.expect h pay = independent p h pay := by
  induction p generalizing h n with
  | done => rfl
  | query k f ih =>
    obtain ⟨m,step,rest⟩ := ok
    rw [Algo.expect,independent]
    unfold next at step
    by_cases raw : branch k.1 = none
    · rw [ite_eq_left raw] at step ⊢
      cases step
      cases hit : h.lookup k with
      | some x => exact ih x h n clear (rest x)
      | none =>
        apply Finset.expect_congr rfl
        intro x _
        refine ih x _ n ?_ (rest x)
        intro e mem he
        rcases List.mem_append.mp mem with old | last
        · exact clear e old he
        · obtain rfl := List.mem_singleton.mp last
          exact absurd he (by simp [raw])
    · rw [ite_eq_right raw] at step ⊢
      split at step
      swap
      · contradiction
      rename_i keyed
      cases step
      have miss : h.lookup k = none := by
        cases hit : h.lookup k with
        | none => rfl
        | some x => exact False.elim ((clear _ (DriftLab.Log.mem_of_lookup hit) keyed.1).ne keyed.2.1.symm)
      rw [miss]
      apply Finset.expect_congr rfl
      intro x _
      refine ih x _ _ ?_ (rest x)
      intro e mem he
      rcases List.mem_append.mp mem with old | last
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (clear e old he)
      · obtain rfl := List.mem_singleton.mp last
        change n - 1 < remaining k
        have := keyed.2
        omega

section
variable {Q : Type} {O : Q → Type} {step : Q → ℕ → Option ℕ} {n m : ℕ}

private theorem chain {p : Algo O A} {f : A → Algo O B} {post : B → ℕ → Prop}
    (pre : A → ℕ → Prop) (first : follows step p n pre)
    (rest : ∀ x i, pre x i → follows step (f x) i post) :
    follows step (p.bind f) n post := by
  induction p generalizing n with
  | done x => exact rest x n first
  | query k g ih =>
    obtain ⟨i,hit,ok⟩ := first
    exact ⟨i,hit,fun x => ih x (ok x)⟩

private def phase (step : Q → ℕ → Option ℕ) (p : Check O A) (n m : ℕ) :=
  follows step p.run n (fun x i => ∀ y, x = some y → i = m)

private theorem seq {p : Check O A} {f : A → Check O B} {k : ℕ}
    (x : phase step p n m) (y : ∀ t, phase step (f t) m k) :
    phase step (p >>= f) n k := by
  unfold phase at *
  apply chain _ x
  rintro (_|t) i h
  · change ∀ z, (none : Option B) = some z → i = k
    simp
  · rw [h t rfl]
    exact y t

private theorem stop (v : Option A) : phase step (⟨.done v⟩ : Check O A) n n := by
  exact fun _ _ => rfl

private theorem draw (q : Q) (hit : step q n = some m) :
    phase step (ask (O := O) q) n m :=
  ⟨m,hit,fun _ _ _ => rfl⟩
end

private theorem port {a : Stamp} {n m : ℕ} (c : Online.Context) (p : Check (Online.Reply c) A)
    (ok : phase (fun k => next a ⟨c,k⟩) p n m) : phase (next a) (atKey c p) n m := by
  unfold phase at *
  change follows _ (scope c p.run) _ _
  generalize p.run = q at *
  induction q generalizing n with
  | done => exact ok
  | query k f ih =>
    obtain ⟨i,hit,rest⟩ := ok
    exact ⟨i,hit,fun x => ih x (rest x)⟩

private theorem rawPhase {a : Stamp} {n : ℕ} (p : Check (Online.Reply .raw) A) :
    phase (next a) (atKey .raw p) n n := by
  apply port
  unfold phase
  induction p.run with
  | done => exact fun _ _ => rfl
  | query k f ih => exact ⟨n,by simp [next,branch],ih⟩

open DriftLab.Folding Inner

private theorem roundsPhase {q : Shape} {D : Type} (O : D → Type) (tail : ℕ)
    (step : Outer.Key GF128 q D → ℕ → Option ℕ)
    (probes : ∀ {n} (x : State GF128 q (n+1)) u v,
      step (.probes x u v) (tail + 2*n + 2) = some (tail + 2*n + 1))
    (close : ∀ {n} (x : State GF128 q (n+1)) u v p y i,
      step (.close x u v p y i) (tail + 2*n + 1) = some (tail + 2*n))
    (n : ℕ) (x : State GF128 q n) (m : Wire.Rounds GF128 q n) :
    phase step (useAlgo (foldVerifier O q n x m)) (tail + 2*n) tail := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [show tail + 2*(n+1) = tail + 2*n + 2 by omega]
    exact ⟨_,probes x m.1.toHeader.packet m.1.origin,fun p =>
      ⟨_,close x _ _ p m.1.endpoints m.1.nonce,fun c => ih _ m.2⟩⟩

private theorem sequence_ok (x : Statement) (p : Proof) :
    phase (next x.first) (verifier x p) (start + 2*First.shape.depth + 1) 0 := by
  unfold verifier verifyStages
  refine seq (m := start + 2*First.shape.depth) ?_ (fun points => ?_)
  · apply port
    apply draw
    simp [next,branch,remaining,stage]
  refine seq (m := start) ?_ (fun first => ?_)
  · apply port
    apply roundsPhase
    all_goals intros; simp [next,branch,remaining,stage]
  refine seq (m := left + 2*Second.shape.depth) ?_ (fun second => ?_)
  · unfold link
    refine seq (m := start-1) ?_ (fun _ => ?_)
    · apply port; apply draw; simp [next,branch,remaining,between,start]
    refine seq (m := start-2) ?_ (fun _ => ?_)
    · apply port; apply draw; simp [next,branch,remaining,between,start]
    refine seq (stop _) (fun _ => ?_)
    refine seq (rawPhase _) (fun _ => ?_)
    refine seq (stop _) (fun _ => ?_)
    refine seq (m := start-3) ?_ (fun _ => ?_)
    · apply port; apply draw; simp [next,branch,remaining,between,start]
    exact seq (stop _) (fun _ => stop _)
  refine seq (m := left) ?_ (fun _ => ?_)
  · apply port
    apply roundsPhase
    all_goals intros; simp [next,branch,remaining,between,stage]
  refine seq (m := 1 + 2*Third.shape.depth) ?_ (fun _ => ?_)
  · unfold link
    refine seq (m := left-1) ?_ (fun _ => ?_)
    · apply port; apply draw; simp [next,branch,remaining,between,left]
    refine seq (m := left-2) ?_ (fun _ => ?_)
    · apply port; apply draw; simp [next,branch,remaining,between,left]
    refine seq (stop _) (fun _ => ?_)
    refine seq (rawPhase _) (fun _ => ?_)
    refine seq (stop _) (fun _ => ?_)
    refine seq (m := left-3) ?_ (fun _ => ?_)
    · apply port; apply draw; simp [next,branch,remaining,between,left]
    exact seq (stop _) (fun _ => stop _)
  refine seq (m := 1) ?_ (fun _ => ?_)
  · apply port
    apply roundsPhase
    all_goals intros; simp [next,branch,remaining,between,stage]
  refine seq (m := 0) ?_ (fun _ => stop _)
  unfold Boundary.close
  refine seq (stop _) (fun _ => ?_)
  refine seq (m := 0) ?_ (fun _ => ?_)
  · apply port; apply draw; simp [next,branch,remaining]
  refine seq (stop _) (fun _ => ?_)
  refine seq (rawPhase _) (fun _ => ?_)
  exact seq (stop _) (fun _ => stop _)

/-- Equality for any continuation, including one that sees the final log.
Freshness is required only at entry. Every subsequent key is checked here. -/
theorem freshChallenges (x : Statement) (p : Proof) (h : Online.Log)
    (fresh : Fresh h x.first) (pay : Online.Log → Option Exits → ℝ) :
    (verifier x p).run.expect h pay = independent (verifier x p).run h pay :=
  replace x.first _ pay h _ (fun e mem hit => (fresh e mem hit).elim) _ (sequence_ok x p)

/-! An adaptive sender may generate messages between challenges and perform
arbitrary compression queries. Only the sequence of structured keys must
be possible on the verifier for some proof, which can depend on the path. -/
def prefixOf (p : Algo Online.Oracle A) (keys : List Request) : Prop :=
  match keys, p with
  | [], _ => True
  | _ :: _, .done _ => False
  | k :: ks, .query q f => q = k ∧ ∃ y, prefixOf (f y) ks

def challenges (ks : List Request) := ks.filter (fun k => (branch k.1).isSome)

def Plays (x : Statement) (sender : Algo Online.Oracle A) :=
  ∀ ks, prefixOf sender ks → ∃ (p : Proof) (vs : List Request),
    prefixOf (verifier x p).run vs ∧ challenges ks = challenges vs

private def ordered (a : Stamp) (n : ℕ) : List Request → Prop
  | [] => True
  | k :: ks => ∃ m, next a k n = some m ∧ ordered a m ks

private theorem prepend (a : Stamp) (n : ℕ) (k : Request) (ks : List Request) :
    ordered a n (challenges (k :: ks)) ↔
      ∃ m, next a k n = some m ∧ ordered a m (challenges ks) := by
  cases h : branch k.1 with
  | none => simp [challenges,next,h]
  | some b => simp [challenges,h,ordered]

private theorem prefix_order {p : Algo Online.Oracle A} {a : Stamp} {n : ℕ}
    {post : A → ℕ → Prop} (ok : follows (next a) p n post)
    (ks : List Request) (path : prefixOf p ks) : ordered a n (challenges ks) := by
  induction ks generalizing p n with
  | nil => trivial
  | cons k ks ih =>
    cases p with
    | done => contradiction
    | query q f =>
      obtain ⟨rfl,y,path⟩ := path
      obtain ⟨m,eq,rest⟩ := ok
      exact (prepend ..).mpr ⟨m,eq,ih (rest y) path⟩

private theorem follows_of_order {a : Stamp} {n : ℕ} (p : Algo Online.Oracle A)
    (ok : ∀ ks, prefixOf p ks → ordered a n (challenges ks)) :
    follows (next a) p n (fun _ _ => True) := by
  induction p generalizing n with
  | done => trivial
  | query q f ih =>
    obtain ⟨m,eq,_⟩ := (prepend ..).mp (ok [q] ⟨rfl,Classical.arbitrary _,by simp [prefixOf]⟩)
    refine ⟨m,eq,fun y => ih y ?_⟩
    intro ks path
    obtain ⟨i,hit,rest⟩ := (prepend ..).mp (ok (q :: ks) ⟨rfl,y,path⟩)
    exact Option.some.inj (hit.symm.trans eq) ▸ rest

/-- No fixed proof is required. The continuation can run a verifier
or observer on the populated oracle, after publication or refusal. -/
theorem adaptiveChallenges (x : Statement) (sender : Algo Online.Oracle A) (plays : Plays x sender)
    (h : Online.Log) (fresh : Fresh h x.first) (pay : Online.Log → A → ℝ) :
    sender.expect h pay = independent sender h pay := by
  apply replace x.first _ _ _ (start + 2*First.shape.depth + 1)
    (fun e mem hit => (fresh e mem hit).elim) (fun _ _ => True)
  apply follows_of_order
  intro ks path
  obtain ⟨p,vs,seen,eq⟩ := plays ks path
  rw [eq]
  exact prefix_order (sequence_ok x p) vs seen

open FiatShamir.Blake3 (Digest)

private theorem stale {U : Type} [Fintype U] (h : Online.Log) (x : U → Statement)
    (distinct : Function.Injective fun d => (x d).first)
    (bad : U → Prop) (ok : ∀ d, Fresh h (x d).first → ¬bad d) :
    DriftLab.Coding.chance bad ≤ (h.length : ℝ) / Fintype.card U := by
  let seen := (h.map fun e => branch e.input.1).toFinset
  have size : (Finset.univ.filter bad).card ≤ h.length := by
    apply le_trans (b := seen.card) _ (List.toFinset_card_le _ |>.trans (by simp))
    apply Finset.card_le_card_of_injOn (fun d => some (x d).first)
    · intro d hd
      change d ∈ Finset.univ.filter bad at hd
      have failed := (Finset.mem_filter.mp hd).2
      by_contra absent
      exact ok d (fun e mem eq => absent
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,mem,eq⟩))) failed
    · exact fun _ _ _ _ eq => distinct (Option.some.inj eq)
  rw [DriftLab.Coding.chance_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)

/-- For a uniform 256-bit value that determines distinct first stamps
after the prior log is fixed, at most one value per query can interfere.
This is a condition on stamp generation, separate from extraction. -/
theorem priorQueries (h : Online.Log) (x : Digest → Statement)
    (distinct : Function.Injective fun d => (x d).first)
    (sender : Digest → Algo Online.Oracle A) (plays : ∀ d, Plays (x d) (sender d))
    (pay : Digest → Online.Log → A → ℝ) :
    DriftLab.Coding.chance (fun d =>
      (sender d).expect h (pay d) ≠ independent (sender d) h (pay d)) ≤
      (h.length : ℝ) / 2^256 := by
  have bound := stale h x distinct
    (fun d => (sender d).expect h (pay d) ≠ independent (sender d) h (pay d))
    (fun d fresh diff => diff (adaptiveChallenges (x d) (sender d) (plays d) h fresh (pay d)))
  rwa [FiatShamir.Blake3.stateSize,Nat.cast_pow,Nat.cast_ofNat] at bound

end Review.OuterProof
