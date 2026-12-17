import Boundary.Program
import Ironwood.Online.Backward
import Ironwood.Online.Setup

/-! Public verification, in protocol order. The three fold states and
reconstructed column are computed here. No word or extractor is an input. -/
noncomputable section
namespace Ironwood.Boundary.RSM2
open DriftLab Outer Outer.Family Inner Commitment Binary Folding Online Check
open Routes (Closed)
open scoped Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

abbrev Claim := Binary.Sum GF128 First.shape.m First.shape.depth

structure Stages where
  entryValues : Fin First.shape.anchors → GF128
  firstRounds : Wire.Rounds GF128 First.shape First.shape.depth
  second : LinkMessage Second.shape
  third : LinkMessage Third.shape
  last : Terminal.Message GF128
  open₁ : Disclosure First.schedule
  open₂ : Disclosure Second.schedule
  open₃ : Opening GF128 Third.schedule

variable {s : Schedule} {b : Shape} {K : Type} [Fintype K]
abbrev Channel (s : Schedule) (b : Shape) :=
  Link.Oracle Closed GF128 s.Position s.shape b s.queries

/-- Authenticate the old leaves before drawing the mixing weights.
The caller identifies the stage's own query space. -/
def link (port : ∀ {A : Type}, Check (Channel s b) A → Game A)
    (encode : s.Encoder GF128)
    (layout : Table GF128 s.shape.m 0 ≃ₗ[GF128] Table GF128 b.m b.depth)
    (fmt : Layout (Cube s.shape.depth GF128)) (a : Stamp)
    (x : State GF128 s.shape 0) (m : LinkMessage b) (o : Disclosure s) :
    Game (State GF128 b 0) := do
  let ((values,positionId,weightId,_),rounds) := m
  let points ← port (ask (O := Channel s b) .entry)
  let pin : Link.Context GF128 s.shape b := (x,⟨points,values⟩)
  let reservation ← port (ask (O := Channel s b) (.outside (.positions pin positionId)))
  let sample := Link.reveal reservation
  let z : Link.Opened GF128 s.Position s.shape b s.queries := ⟨pin,positionId.1,sample⟩
  require (x.ok ∧ Wire.linear x ∧ sample.1 = 0)
  let valid ← atKey .raw (useAlgo (o.opening.check fmt a.root x.path sample.2 o.values))
  require valid
  let coins ← port (ask (O := Channel s b) (.outside (.weights z weightId)))
  require (coins.1 = 0)
  let claim := ((Link.batchAt (b := b) encode layout x sample.2 o.values).mix coins.2).claim
  port (useAlgo (foldVerifier (Link.Result (I := s.Position) (a := s.shape) (b := b)
    (j := s.queries) Closed) b b.depth
    (Folding.start claim points values) rounds))

def close (a b c : Stamp) (z : Terminal.Exit GF128) (m : Terminal.Message GF128)
    (o : Opening GF128 Third.schedule) : Game (Terminal.Column GF128) := do
  let (coordinates,nonce) := m
  let col ← need (Terminal.reconstruct z coordinates)
  let draw ← atKey (.terminal a b c) (useAlgo (Terminal.ask Closed z coordinates nonce))
  require (draw.1 = 0 ∧ z.exact col)
  let values := fun j => RS.exitCode.encode (col Fin.elim0) (draw.2 j)
  let valid ← atKey .raw (useAlgo (o.check LaneCodec.third c.root z.path draw.2 values))
  require valid
  pure col

def verifyStages (a b c : Stamp) (points : Pins GF128 First.shape)
    (claim : Claim) (m : Stages) : Game Exits := do
  let x ← atKey (.first a) (useAlgo (foldVerifier Closed First.shape First.shape.depth
    (Folding.start claim points m.entryValues) m.firstRounds))
  let y ← link (s := First.schedule) (b := Second.shape) (atKey (.second a b))
    RS.primary.encode (Link.splitColumn GF128 4 12)
    LaneCodec.first a x m.second m.open₁
  let z ← link (s := Second.schedule) (b := Third.shape) (atKey (.third a b c))
    RS.secondary.encode (Link.splitColumn GF128 5 7)
    LaneCodec.second b y m.third m.open₂
  let col ← close a b c z m.last m.open₃
  pure ⟨a.root,b.root,c.root,x.path,y.path,z.path,col⟩

section Proofs
variable {l : Online.Log}

theorem link_ok (port : ∀ {A : Type}, Check (Channel s b) A → Game A)
    (log : DriftLab.Log (Channel s b))
    (sound : ∀ {A} (v : Check (Channel s b) A) r, Pass l (port v) r ↔ Pass log v r)
    (L : Link GF128 s.Position K s.shape b s.queries)
    (fmt : Layout (Cube s.shape.depth GF128)) (a : Stamp)
    (x : State GF128 s.shape 0) (m : LinkMessage b) (o : Disclosure s) (y : State GF128 b 0)
    (ok : Pass l (link port L.old.encode L.layout fmt a x m o) y) :
    Linked L fmt a (raw l) log x m o y := by
  simp only [link,pass_bind,sound,pass_use,pass_key,pass_require,pass_ask] at ok
  obtain ⟨u,hu,z,hz,_,⟨ready,linear,tag⟩,_,auth,_,checked,c,hc,_,mix,folds⟩ := ok
  rw [eq_true checked] at auth
  let pin : Link.Context GF128 s.shape b := (x,⟨u,m.1.1⟩)
  refine ⟨pin,⟨pin,m.1.2.1.1,Link.reveal z⟩,c,?_,?_,ready,linear,tag,auth,hc,mix,folds⟩
  · simp only [Link.pinNext,EntryPoint.pin,Algo.replay,hu,Option.bind_some,pin]
    rfl
  · simp only [Link.sample,Algo.replay,hz,Option.bind_some,pin]
    rfl

theorem close_ok (a b c : Stamp) (z : Terminal.Exit GF128) (m : Terminal.Message GF128)
    (o : Opening GF128 Third.schedule) (col : Terminal.Column GF128)
    (ok : Pass l (close a b c z m o) col) :
    Terminal.reconstruct z m.1 = some col ∧ ClosedOut l a b c z m o := by
  simp only [close,pass_bind,pass_key,pass_need,pass_require,pass_use,pass_pure] at ok
  obtain ⟨v,h,d,hd,_,⟨tag,exact⟩,_,auth,_,checked,rfl⟩ := ok
  rw [eq_true checked] at auth
  exact ⟨h,v,d,h,hd,tag,exact,auth⟩

def Stages.transcript (m : Stages) (a b c : Stamp) (claim : Claim)
    (x : State GF128 First.shape 0) (y : State GF128 Second.shape 0)
    (z : Terminal.Exit GF128) : Online.Transcript :=
  ⟨a,b,c,claim,(m.entryValues,m.firstRounds),m.second,m.third,m.last,m.open₁,m.open₂,m.open₃,x,y,z⟩

theorem stages_ok {a b c : Stamp} {points : Pins GF128 First.shape}
    {claim : Claim} {m : Stages} {result : Exits}
    (entry : (slice l (.first a)).lookup .entry = some points)
    (ok : Pass l (verifyStages a b c points claim m) result) :
    ∃ x y z, let t := m.transcript a b c claim x y z
             t.accepts Setup.standard l ∧
               (Terminal.reconstruct z m.last.1).map t.exits = some result := by
  simp only [verifyStages,pass_bind,pass_pure] at ok
  obtain ⟨x,hx,y,hy,z,hz,col,hc,rfl⟩ := ok
  have last := close_ok _ _ _ _ _ _ _ hc
  refine ⟨x,y,z,⟨?_,?_,?_,last.2⟩,by rw [last.1]; rfl⟩
  · rw [pass_key,pass_use] at hx
    change ((reduceStage Closed (First.view RS.primary.encode (fun _ => none))
      (First.schedule.ambiguous RS.primary.encode (fun _ => none))).reduce claim
        (m.entryValues,m.firstRounds)).replay
        (slice l (.first a)) = some x
    rw [reduceStage,Reduction.compose,Algo.replay_bind,public_rounds]
    have beginStage : ((enter Closed (First.view RS.primary.encode (fun _ => none))
        (First.schedule.ambiguous RS.primary.encode (fun _ => none))).reduce claim m.entryValues).replay
        (slice l (.first a)) = some (Folding.start (s := First.shape) claim points m.entryValues) := by
      change ((slice l (.first a)).lookup .entry).bind
        (fun p => some (Folding.start (s := First.shape) claim p m.entryValues)) = _
      rw [entry]; rfl
    rw [beginStage]
    exact hx
  · exact link_ok (l := l) (atKey (.second a b)) (slice l (.second a b)) (fun v r => pass_key l (.second a b) v r) _ _ _ _ _ _ _ hy
  · exact link_ok (l := l) (atKey (.third a b c)) (slice l (.third a b c)) (fun v r => pass_key l (.third a b c) v r) _ _ _ _ _ _ _ hz

end Proofs
end Ironwood.Boundary.RSM2
