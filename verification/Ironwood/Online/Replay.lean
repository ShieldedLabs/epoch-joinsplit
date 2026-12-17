module
public import Ironwood.Online.Accounts

/-! Accepted verifier replays. The two links use the transmitted scalars
and the terminal check computes its own. No verifier read requires the
extractor's word. Authentication justifies replacing these scalars by
word reads inside the corresponding reduction. -/
@[expose] public section
noncomputable section
namespace Ironwood.Online
open DriftLab Outer Outer.Family Inner Commitment Binary Folding
open Routes (Closed)
open scoped Classical

private theorem join {Q : Type} {O : Q → Type} [DecidableEq Q]
    {A B C : Boundary O} {M N : Type} {r : Reduction A B M} {s : Reduction B C N}
    {l x m y n z} (a : (r.reduce x m).replay l = some y)
    (b : (s.reduce y n).replay l = some z) :
    ((r.compose s).reduce x (m,n)).replay l = some z := by
  rw [Reduction.compose,Algo.replay_bind,a]
  exact b

/-- The entire verifier for the remaining folds, with no word argument. -/
def foldVerifier {D : Type} (O : D → Type) (q : Shape) : (n : ℕ) →
    State GF128 q n → Wire.Rounds GF128 q n → Algo (Outer.Answer GF128 q O) (State GF128 q 0)
  | 0, x, _ => .done x
  | n+1, x, m =>
    let a := m.1.toHeader.packet
    .query (.probes x a m.1.origin) fun p =>
    .query (.close x a m.1.origin p m.1.endpoints m.1.nonce) fun c =>
    foldVerifier O q n (advance x a p m.1.endpoints c) m.2

theorem public_rounds {I D : Type} [Fintype I] {q : Shape} (O : D → Type)
    (v : View GF128 I q.m q.depth) (f : Pins GF128 q → Prop) (n : ℕ) :
    (rounds O v f n).reduce = foldVerifier O q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x m
    rw [rounds,Reduction.compose,ih]
    rfl

theorem public_stage {I D : Type} [Fintype I] {q : Shape} (O : D → Type)
    (v w : View GF128 I q.m q.depth) (f g : Pins GF128 q → Prop) :
    (reduceStage O v f).reduce = (reduceStage O w g).reduce := by
  simp only [reduceStage,Reduction.compose,public_rounds]
  rfl

variable {p : Schedule} {b : Shape} {K : Type} [Fintype K]

abbrev LinkMessage (b : Shape) :=
  ((Fin b.anchors → GF128) × Link.Trial × Link.Trial × Unit) × Wire.Rounds GF128 b b.depth

structure Disclosure (p : Schedule) where
  opening : Opening GF128 p
  values : Fin p.queries → GF128

variable (L : Link GF128 p.Position K p.shape b p.queries)
    (fmt : Layout (Cube p.shape.depth GF128)) (a : Stamp)
    (h : Commitment.History)
    (l : DriftLab.Log (Link.Oracle Closed GF128 p.Position p.shape b p.queries))
    (x : State GF128 p.shape 0) (m : LinkMessage b) (o : Disclosure p) (y : State GF128 b 0)

/-- Pin the successor, sample and authenticate the predecessor, then mix
the authenticated values into the claim before folding the successor. -/
def Linked : Prop :=
  ∃ (u : Link.Context GF128 p.shape b) (z : Link.Opened GF128 p.Position p.shape b p.queries)
      (c : Link.Mix z),
    ((L.pinNext Closed).reduce x m.1.1).replay l = some u ∧
    ((L.sample Closed).reduce u m.1.2.1).replay l = some z ∧
    z.prior.1.ok ∧ Wire.linear z.prior.1 ∧ z.sample.1 = 0 ∧
    (o.opening.check fmt a.root z.prior.1.path z.sample.2 o.values).replay h = some True ∧
    l.lookup (.outside (.weights z m.1.2.2.1)) = some c ∧ c.1 = 0 ∧
    let claim := ((L.batchWith z o.values).mix c.2).claim
    (foldVerifier (Link.Result (I := p.Position) (a := p.shape) (b := b) (j := p.queries) Closed)
      b b.depth
      (Folding.start claim z.prior.2.points z.prior.2.values) m.2).replay l = some y

/-- A verifier uses only the public encoder and the column layout. -/
theorem linked_congr (R : Link GF128 p.Position K p.shape b p.queries)
    (enc : L.old.encode = R.old.encode) (layout : L.layout = R.layout) :
    Linked L fmt a h l x m o y ↔ Linked R fmt a h l x m o y := by
  have batch (z : Link.Opened GF128 p.Position p.shape b p.queries) :
      L.batchWith z o.values = R.batchWith z o.values := by
    unfold Link.batchWith Link.batchAt
    congr 1
    · simp only [Link.pull,layout]
    · funext i
      rcases i with i | i | i <;> simp only [Link.evaluation,Link.pull,layout,enc]
  simp only [Linked,batch]
  exact Iff.rfl

variable {L fmt a h l x m o y}

theorem linked_replay (read : Reads p fmt h a.root L.old.word)
    (link : Linked L fmt a h l x m o y) :
    ((L.through Closed).reduce x m).replay l = some y := by
  obtain ⟨u,z,c,pin,sample,ok,linear,tag,auth,coins,passed,folds⟩ := link
  have leaves := o.opening.link L z read auth
  have valid : L.validOpen z :=
    ⟨ok,linear,tag,fun j => by rw [leaves]; rfl⟩
  have batch : L.batch z = L.batchWith z o.values := by
    unfold Link.batch
    congr 1
    funext j
    rw [leaves]
    rfl
  have mix : ((L.mix Closed).reduce z m.1.2.2.1).replay l =
      some (((L.batchWith z o.values).mix c.2).claim,z.prior.2) := by
    simp only [Link.mix,Algo.replay,coins,Option.bind_some,Link.claim,valid,passed,
      and_self,ite_true,batch]
    rfl
  unfold Link.through Link.reduce
  refine join (join pin (join sample (join mix rfl))) ?_
  rw [public_rounds]
  exact folds

variable (l : Log) (a b c : Stamp)

/-- Terminal authentication has no transmitted folded scalars. -/
def ClosedOut (z : Terminal.Exit GF128) (m : Terminal.Message GF128)
    (o : Opening GF128 Third.schedule) : Prop :=
  ∃ h draw, Terminal.reconstruct z m.1 = some h ∧
    (Terminal.ask Closed z m.1 m.2).replay (slice l (.terminal a b c)) = some draw ∧
    draw.1 = 0 ∧ z.exact h ∧
    (o.check LaneCodec.third c.root z.path draw.2
      (fun j => RS.exitCode.encode (h Fin.elim0) (draw.2 j))).replay
      (raw l) = some True

variable {l a b c}

theorem closed_replay {z : Terminal.Exit GF128} {m : Terminal.Message GF128}
    {o : Opening GF128 Third.schedule}
    (read : Reads Third.schedule LaneCodec.third (raw l) c.root (three l c))
    (close : ClosedOut l a b c z m o) :
    ((finish l c).reduce z m).replay (slice l (.terminal a b c)) = some True := by
  obtain ⟨h,draw,found,sampled,tag,exact,auth⟩ := close
  have pass := (o.terminal (RS.finalView (three l c))
    z h draw read auth).mpr ⟨tag,exact⟩
  simp only [finish,Terminal.finish,found,Algo.replay_bind,sampled,Option.bind_some,Algo.replay,
    pass]

end Ironwood.Online
