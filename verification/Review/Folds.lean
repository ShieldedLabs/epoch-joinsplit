import Review.Search
import Ironwood.Online.Replay

/-! The adaptive fold sender, shared by all three stages. A failed work
search stops the attempt. Only successful nonces go into the proof. -/
noncomputable section
namespace Review.Sender
open DriftLab Ironwood Outer Inner Online Binary Folding Ironwood.Boundary Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

variable {D : Type} (O : D → Type) {s : Shape} {n : ℕ}

def closeKey (x : State GF128 s (n+1)) (a : Packet GF128 s)
    (p : Points GF128 s n) (e : Folding.Reply GF128 s n) (i : Nonce s) :
    Outer.Key GF128 s D := .close x a default p e i

theorem distinctClose (x : State GF128 s (n+1)) (a : Packet GF128 s)
    (p : Points GF128 s n) (e : Folding.Reply GF128 s n) :
    Function.Injective (closeKey (D := D) x a p e) := by
  intro i j eq
  cases eq
  rfl

def work (ids : List (Nonce s)) (x : State GF128 s (n+1)) (a : Packet GF128 s)
    (p : Points GF128 s n) (e : Folding.Reply GF128 s n) :=
  Search.find (O := Outer.Answer GF128 s O) (closeKey x a p e)
    (m := 2^s.workBits) (fun _ => Equiv.refl (Coins GF128 s n)) ids

structure Result (s : Shape) (n : ℕ) where
  message : Wire.Rounds GF128 s n
  exit : State GF128 s 0
  column : Table GF128 s.m 0

def rounds (ids : List (Nonce s)) : (n : ℕ) → State GF128 s n → Table GF128 s.m n →
    Check (Outer.Answer GF128 s O) (Result s n)
  | 0, x, t => pure ⟨(),x,t⟩
  | n+1, x, t => do
    let head := Wire.header x t
    let p ← ask (O := Outer.Answer GF128 s O) (.probes x head.packet default)
    let e := answer p t
    let (i,r,w) ← work O ids x head.packet p e
    let y := advance x head.packet p e (0,r,w)
    let rest ← rounds ids n y (fold r t)
    pure ⟨(⟨⟨head,e,i⟩,default⟩,rest.message),rest.exit,rest.column⟩

/-- An honest release is accepted by the actual public folding algorithm
on the same log. Its exit is linear, all evaluations hold individually,
and the private column is the projection along the verifier's path. -/
theorem correct (ids : List (Nonce s)) (l : DriftLab.Log (Outer.Answer GF128 s O))
    (original : Table GF128 s.m s.depth) (x : State GF128 s n)
    (t : Table GF128 s.m n) (r : Result s n)
    (path : x.path.apply original = t) (exact : x.exact t) (linear : Wire.linear x)
    (pass : Pass l (rounds O ids n x t) r) :
    (foldVerifier O s n x r.message).replay l = some r.exit ∧
    r.exit.exact r.column ∧ Wire.linear r.exit ∧ r.exit.path.apply original = r.column := by
  induction n with
  | zero =>
    rw [rounds,pass_pure] at pass
    subst r
    exact ⟨rfl,exact,linear,path⟩
  | succ n ih =>
    rw [rounds,pass_bind] at pass
    obtain ⟨p,probe,pass⟩ := pass
    rw [pass_ask] at probe
    simp only [pass_bind,pass_pure] at pass
    obtain ⟨⟨i,u,w⟩,tried,out,tail,rfl⟩ := pass
    let a := (Wire.header x t).packet
    let e := answer p t
    let c : Coins GF128 s n := (0,u,w)
    have hit : l.lookup (.close x a default p e i) = some c :=
      Search.winner (closeKey x a p e) (O := Outer.Answer GF128 s O)
        (m := 2^s.workBits) (fun _ => Equiv.refl (Coins GF128 s n)) _ _ _ _ tried
    have step : (advance x a p e c).exact (fold u t) := by
      unfold a e
      rw [Wire.honest_packet x t linear]
      exact advance_exact x t p c exact rfl
    obtain ⟨played,final⟩ := ih (advance x a p e c) (fold u t) out
      (congrArg (fold u) path) step (Wire.stays_linear x linear a p e c) tail
    refine ⟨?_,final⟩
    simp only [foldVerifier,Algo.replay,probe,Option.bind_some]
    rw [hit]
    exact played

variable [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]

/-- Closing a fold samples an unbiased scalar and mixing vector when work
succeeds. The remaining mass goes to refusal, including on the last fold
where there is no mixing vector. -/
theorem workLaw (x : State GF128 s (n+1)) (a : Packet GF128 s)
    (p : Points GF128 s n) (e : Folding.Reply GF128 s n)
    (l : DriftLab.Log (Outer.Answer GF128 s O))
    (fresh : ∀ i, l.lookup (.close x a default p e i) = none)
    [Fintype (Weights GF128 n (s.fresh n))] [Nonempty (Weights GF128 n (s.fresh n))]
    (pay : GF128 × Weights GF128 n (s.fresh n) → ℝ) (abort : ℝ) :
    (work O (List.finRange _) x a p e).run.expect l (fun _ r => r.elim abort (fun z => pay z.2)) =
      let fail := (1 - 1 / (2:ℝ)^s.workBits) ^ (2^(s.workBits+7) : ℕ)
      (1 - fail) * (𝔼 z, pay z) + fail * abort := by
  have law := Search.law (closeKey x a p e) (O := Outer.Answer GF128 s O)
    (m := 2^s.workBits) (fun _ => Equiv.refl (Coins GF128 s n))
    _ ((List.nodup_finRange _).map (distinctClose x a p e)) l (fun i _ => fresh i) pay abort
  rw [List.length_finRange,Nat.cast_pow,Nat.cast_ofNat] at law
  exact law

end Review.Sender
