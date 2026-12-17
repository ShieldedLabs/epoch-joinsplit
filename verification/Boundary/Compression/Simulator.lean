import Security.Verifier
import Boundary.Compression.Online

/-! Numerical obligations for the online interpreter, including the real
verifier and the adversary in the same run. Only an actual acceptance
needs a protocol-specific replay proof. -/
noncomputable section
namespace Ironwood.Boundary
open DriftLab
open scoped Classical
set_option maxHeartbeats 850000

section
variable {Q X Y : Type} {O : Q → Type} [DecidableEq Q] {h l : Log O}

theorem Executes.fresh {k : Q} {next : O k → Algo O X} {x : X}
    (path : Executes (.query k next) h l x) (miss : h.lookup k = none) :
    ∃ a, Executes (next a) (h ++ [⟨k,a⟩]) l x := by
  cases path with
  | hit seen => rw [seen] at miss; contradiction
  | miss _ rest => exact ⟨_,rest⟩

theorem Executes.bind {g : Algo O X} {next : X → Algo O Y} {y : Y}
    (path : Executes (g.bind next) h l y) :
    ∃ m x, Executes g h m x ∧ Executes (next x) m l y := by
  induction g generalizing h with
  | done x => exact ⟨_,x,.done x h,path⟩
  | query k f ih =>
    rw [Algo.bind] at path
    cases path with
    | hit seen rest =>
      obtain ⟨m,x,p,q⟩ := ih _ rest
      exact ⟨m,x,.hit seen p,q⟩
    | miss fresh rest =>
      obtain ⟨m,x,p,q⟩ := ih _ rest
      exact ⟨m,x,.miss fresh p,q⟩

end

namespace Simulator
open Speculation
variable {X : Type}

theorem length {g : Security.Game X} {q : ℕ} (cap : g.within q)
    {l m : RawLog} {x : X} (path : Executes (Raw.program g) l m x) :
    m.length ≤ l.length + q := by
  induction g generalizing l q with
  | done x => rw [Raw.program] at path; cases path; omega
  | ask k f ih =>
    cases q with
    | zero => exact False.elim cap
    | succ q =>
      rw [Raw.program] at path
      cases path with
      | hit seen rest => exact (ih _ (cap _) rest).trans (by omega)
      | miss fresh rest => exact (ih _ (cap _) rest).trans (by simp; omega)

variable {v : Security.Verify} {u : Security.Setup} {q : ℕ}
  {a : Security.Game (Security.Public × Security.Proof)}

theorem raw_length (limits : Security.VerifierLimits v u) (cap : a.within q)
    {l : RawLog} {z} (path : Executes (Raw.run v u a) [] l z) :
    l.length ≤ q + Security.verifierCalls := by
  obtain ⟨m,⟨x,π⟩,pre,post⟩ := path.bind
  obtain ⟨t,b,check,out⟩ := post.bind
  cases out
  have first := length cap pre
  have second := length (limits x π).1 check
  simp only [List.length_nil] at first
  omega

variable (rule : Rule)

/-- A witness for the states reached at each first answer. Repeated
calls neither consume a fresh draw nor change this witness. -/
inductive Walk : RawLog → Online.Log → Codec → Prop
  | start : Walk [] [] identity
  | pass {l h c k} (prev : Walk l h c) (missing : Log.lookup l k = none)
      (plain : rule l h c k = none) (a : Security.Answer) :
      Walk (l ++ [⟨k,c k a⟩]) (h ++ [⟨rawKey k,a⟩]) c
  | assign {l h c k} {o : Offer h c} (prev : Walk l h c) (missing : Log.lookup l k = none)
      (picked : rule l h c k = some o) (y : Online.Oracle o.query) (a : Security.Answer) :
      Walk (l ++ [⟨k,o.update y k a⟩]) (h ++ [⟨o.query,y⟩] ++ [⟨rawKey k,a⟩]) (o.update y)

theorem execution {g : Algo Raw.O X} {l m : RawLog} {h u : Online.Log} {c : Codec}
    {s : ℕ} {x : X} (track : Tracks l h) (paid : Tally h l.length s) (order : s ≤ l.length)
    (walk : Walk rule l h c) (path : Executes (execute rule g l h c) h u (m,x)) :
    Executes g l m x ∧ (∃ j ≤ m.length, Tally u m.length j) ∧ ∃ d, Walk rule m u d := by
  induction g generalizing l h c s with
  | done y =>
    rw [execute] at path
    cases path
    exact ⟨.done _ _,⟨s,order,paid⟩,c,walk⟩
  | query k next ih =>
    rw [execute] at path
    cases old : l.lookup k with
    | some a =>
      rw [old] at path
      obtain ⟨step,bound⟩ := ih a track paid order walk path
      exact ⟨.hit old step,bound⟩
    | none =>
      rw [old] at path
      have emit (w : Online.Log) (d : Codec) (j : ℕ)
          (tr : Tracks l w) (count : Tally w l.length j) (le : j ≤ l.length + 1)
          (step : ∀ a : Security.Answer, Walk rule (l ++ [⟨k,d k a⟩]) (w ++ [⟨rawKey k,a⟩]) d)
          (run : Executes (Algo.query (O := Online.Oracle) (rawKey k) fun a =>
            execute rule (next (d k a)) (l ++ [⟨k,d k a⟩]) (w ++ [⟨rawKey k,a⟩]) d)
              w u (m,x)) :
          Executes (.query k next) l m x ∧ (∃ j ≤ m.length, Tally u m.length j) ∧ ∃ d, Walk rule m u d := by
        obtain ⟨a,rest⟩ := run.fresh (tr k old)
        have bill := count.compression le k a
        have eq : (l ++ [(⟨k,d k a⟩ : DriftLab.Entry Raw.O)]).length = l.length+1 := by simp
        obtain ⟨step,bound⟩ := ih _ (tr.emit k a (d k a)) (eq.symm ▸ bill) (eq.symm ▸ le) (step a) rest
        exact ⟨.miss old step,bound⟩
      cases selected : rule l h c k with
      | none =>
        simp only [selected] at path
        exact emit h c s track paid (by omega) (.pass walk old selected ·) path
      | some o =>
        simp only [selected] at path
        obtain ⟨y,rest⟩ := path.fresh o.fresh
        exact emit _ (o.update y) (s+1) (track.draw o.structured y)
          (paid.draw o.structured o.query.2 y) (by omega) (.assign walk old selected y ·) rest

def view (z : RawLog × Security.Public × Security.Proof × Bool) : View :=
  ⟨Raw.history z.1,z.2.1,z.2.2.1,z.2.2.2⟩

def program (v : Security.Verify) (u : Security.Setup)
    (a : Security.Game (Security.Public × Security.Proof)) :=
  (execute rule (Raw.run v u a) [] [] identity).bind fun z => .done (view z)

theorem distribution (event : View → Prop) :
    (Raw.run v u a).prob (fun l (x,π,b) => event ⟨Raw.history l,x,π,b⟩) =
      (program rule v u a).prob (fun _ z => event z) := by
  unfold Algo.prob program
  rw [Algo.expect_bind]
  exact (law rule (Raw.run v u a) (fun z => if event (view z) then 1 else 0)).symm

theorem cost (limits : Security.VerifierLimits v u) (cap : a.within q) :
    (program rule v u a).expect [] (fun h _ => Composition.bound h) ≤
      Composition.ceiling (q + Security.verifierCalls) := by
  apply Tally.expected
  intro h z path
  obtain ⟨m,⟨l,x⟩,run,done⟩ := path.bind
  cases done
  obtain ⟨raw,⟨j,le,bill⟩,_⟩ := execution rule (by simp [Tracks,Log.lookup]) Tally.empty
    (Nat.zero_le _) .start run
  have bound := raw_length limits cap raw
  exact ⟨l.length,j,bill,bound,le.trans bound⟩

theorem loss (limits : Security.VerifierLimits v u) (cap : a.within q) (domain : Security.Digest) :
    let n : ℝ := q + Security.verifierCalls
    (program rule v u a).prob (fun h z => ¬faithful (program rule v u a) domain h z)
      ≤ 3*n*(n+1)/2^256 :=
  faithful_loss limits cap _ domain (distribution rule)

end Simulator
end Ironwood.Boundary
