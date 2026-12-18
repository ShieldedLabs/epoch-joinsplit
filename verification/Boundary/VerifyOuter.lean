import Boundary.Authentication
import Boundary.Program
import Ironwood.Online.Backward
import Boundary.Equations

/-! Public verification, in protocol order. The three fold states and
reconstructed column are computed here. No word or extractor is an input. -/
noncomputable section
namespace Ironwood.Boundary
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
def folds {D : Type} {O : D → Type} {q : Shape}
    (x : State GF128 q q.depth) (m : Wire.Rounds GF128 q q.depth) :=
  useAlgo (foldVerifier O q q.depth x m)

/-- Authenticate the old leaves before drawing the mixing weights. -/
def link (port : ∀ {A : Type}, Check (transition s b) A → Check Online.Oracle A)
    (join : Table GF128 b.m b.depth → Table GF128 s.shape.m 0)
    {n : ℕ} (id : BitVec 16) (width : 2^s.shape.depth = n*4) (a : Stamp)
    (x : State GF128 s.shape 0) (m : LinkMessage b) (o : Disclosure s)
    (enc : s.Column GF128 → s.Position → GF128 := fun t i => encode t i.val) :
    Check Online.Oracle (State GF128 b b.depth) := do
  let (values,positionId,weightId,_) := m.1
  let points ← port (ask (O := transition s b) .entry)
  -- The next stage’s points and claimed values enter the sampling key.
  let pin : Link.Context GF128 s.shape b := (x,⟨points,values⟩)
  let reservation ← port (ask (O := transition s b) (.outside (.positions pin positionId)))
  let sample := Link.reveal reservation
  let z : Link.Opened GF128 s.Position s.shape b s.queries := ⟨pin,positionId.1,sample⟩
  -- Check the old fold state and the work tag before hashing any openings.
  require (x.ok ∧ Wire.linear x ∧ sample.1 = 0)
  let valid ← atKey .raw (useAlgo (authenticate id width o.opening a.root x.path sample.2 o.values))
  require valid
  -- Only authenticated values may enter the new weighted equation.
  let coins ← port (ask (O := transition s b) (.outside (.weights z weightId)))
  require (coins.1 = 0)
  let claim := carry (s := s) (b := b) enc join x sample.2 o.values coins.2
  pure (Folding.start claim points values)

def close (a b c : Stamp) (z : Terminal.Exit GF128) (m : Terminal.Message GF128)
    (o : Opening GF128 Third.schedule) : Check Online.Oracle (Terminal.Column GF128) := do
  let (coordinates,nonce) := m
  -- Fix the whole column before asking which positions to check.
  let col ← need (solve z coordinates)
  let reservation ← atKey (.terminal a b c) (ask (O := Online.Reply (.terminal a b c)) (.inl (z,coordinates,nonce)))
  let draw := Link.reveal reservation
  require (draw.1 = 0 ∧ z.exact col)
  -- We know all 128 coefficients now, so we can compute the sampled symbols.
  let values := fun j => encode (col Fin.elim0) (draw.2 j).val
  let valid ← atKey .raw (useAlgo (authenticate (n := 8) 2 rfl o c.root z.path draw.2 values))
  require valid
  pure col

def verifyStages (a b c : Stamp) (points : Pins GF128 First.shape)
    (claim : Claim) (m : Stages)
    (enc₁ : First.schedule.Column GF128 → First.Position → GF128 := fun t i => encode t i.val)
    (enc₂ : Second.schedule.Column GF128 → Second.Position → GF128 := fun t i => encode t i.val) :
    Check Online.Oracle Exits := do
  let first := Folding.start (s := First.shape) claim points m.entryValues
  let x ← atKey (.first a) (folds (O := Closed) first m.firstRounds)
  -- The first exit has 16 address bits. Split them into 4 lane and 12 position bits.
  let second ← link (s := First.schedule) (b := Second.shape) (atKey (.second a b))
    (unsplit 4 12) (n := 4) 0 rfl a x m.second m.open₁ enc₁
  let y ← atKey (.second a b) (folds second m.second.2)
  -- Split the second exit’s 12 bits into 5 lane and 7 position bits.
  let third ← link (s := Second.schedule) (b := Third.shape) (atKey (.third a b c))
    (unsplit 5 7) (n := 4) 1 rfl b y m.third m.open₂ enc₂
  let z ← atKey (.third a b c) (folds third m.third.2)
  let col ← close a b c z m.last m.open₃
  -- On acceptance expose three roots, three challenge paths and the last column.
  pure ⟨a.root,b.root,c.root,x.path,y.path,z.path,col⟩

section Proofs
variable {l : Online.Log}

theorem link_ok (port : ∀ {A : Type}, Check (transition s b) A → Check Online.Oracle A)
    (log : DriftLab.Log (transition s b))
    (sound : ∀ {A} (v : Check (transition s b) A) r, Pass l (port v) r ↔ Pass log v r)
    (L : Link GF128 s.Position K s.shape b s.queries)
    {n : ℕ} (id : BitVec 16) (width : 2^s.shape.depth = n*4) (a : Stamp)
    (x : State GF128 s.shape 0) (m : LinkMessage b) (o : Disclosure s) (y : State GF128 b 0)
    {start : State GF128 b b.depth}
    {enc : s.Column GF128 → s.Position → GF128} (code : enc = L.old.encode)
    (ok : Pass l (link port L.layout.symm id width a x m o enc) start)
    (rest : Pass l (port (folds start m.2)) y) :
    Linked L (LaneCodec.layout id _ n width) a (raw l) log x m o y := by
  simp only [link,authenticate_eq,code,carry_eq,pass_bind,sound,pass_use,pass_key,pass_require,pass_ask,pass_pure] at ok
  obtain ⟨u,hu,z,hz,_,⟨ready,linear,tag⟩,_,auth,_,checked,c,hc,_,mix,rfl⟩ := ok
  rw [sound,folds,pass_use] at rest
  rw [eq_true checked] at auth
  let pin : Link.Context GF128 s.shape b := (x,⟨u,m.1.1⟩)
  refine ⟨pin,⟨pin,m.1.2.1.1,Link.reveal z⟩,c,?_,?_,ready,linear,tag,auth,hc,mix,rest⟩
  · simp only [Link.pinNext,EntryPoint.pin,Algo.replay,hu,Option.bind_some,pin]
    rfl
  · simp only [Link.sample,Algo.replay,hz,Option.bind_some,pin]
    rfl

theorem close_ok (a b c : Stamp) (z : Terminal.Exit GF128) (m : Terminal.Message GF128)
    (o : Opening GF128 Third.schedule) (col : Terminal.Column GF128)
    (ok : Pass l (close a b c z m o) col) :
    Terminal.reconstruct z m.1 = some col ∧ ClosedOut l a b c z m o := by
  simp only [close,solve_eq,pass_bind,pass_key,pass_need,pass_require,pass_use,pass_ask,pass_pure] at ok
  obtain ⟨v,h,d,hd,_,⟨tag,exact⟩,_,auth,_,checked,rfl⟩ := ok
  rw [eq_true checked] at auth
  have code (t : Cube 7 GF128) (i : Third.schedule.Position) :
      encode t i.val = RS.exitCode.encode t i := encode_eq (s := Third.schedule) (by decide) (by decide) t i
  erw [show (fun j => encode (v Fin.elim0) ((Link.reveal d).2 j).val) = _ from
    funext fun j => code (v Fin.elim0) ((Link.reveal d).2 j)] at auth
  erw [authenticate_eq] at auth
  refine ⟨h,v,Link.reveal d,h,?_,tag,exact,auth⟩
  simp only [Terminal.ask,Algo.replay,hd,Option.bind_some]

def Stages.transcript (m : Stages) (a b c : Stamp) (claim : Claim)
    (x : State GF128 First.shape 0) (y : State GF128 Second.shape 0)
    (z : Terminal.Exit GF128) : Online.Transcript :=
  ⟨a,b,c,claim,(m.entryValues,m.firstRounds),m.second,m.third,m.last,m.open₁,m.open₂,m.open₃,x,y,z⟩

theorem stages_ok_for (s : Setup)
    {enc₁ : First.schedule.Column GF128 → First.Position → GF128}
    {enc₂ : Second.schedule.Column GF128 → Second.Position → GF128}
    (firstCode : enc₁ = s.first.encode) (secondCode : enc₂ = s.second.encode)
    {a b c : Stamp} {points : Pins GF128 First.shape}
    {claim : Claim} {m : Stages} {result : Exits}
    (entry : (slice l (.first a)).lookup .entry = some points)
    (ok : Pass l (verifyStages a b c points claim m enc₁ enc₂) result) :
    ∃ x y z, let t := m.transcript a b c claim x y z
             t.accepts s l ∧
               (Terminal.reconstruct z m.last.1).map t.exits = some result := by
  simp only [verifyStages,pass_bind,pass_pure] at ok
  obtain ⟨x,hx,_,start₂,y,hy,_,start₃,z,hz,col,hc,rfl⟩ := ok
  have last := close_ok _ _ _ _ _ _ _ hc
  refine ⟨x,y,z,⟨?_,?_,?_,last.2⟩,by rw [last.1]; rfl⟩
  · rw [pass_key,folds,pass_use] at hx
    change ((reduceStage Closed (First.view s.first.encode (fun _ => none))
      (First.schedule.ambiguous s.first.encode (fun _ => none))).reduce claim
        (m.entryValues,m.firstRounds)).replay
        (slice l (.first a)) = some x
    rw [reduceStage,Reduction.compose,Algo.replay_bind,public_rounds]
    have beginStage : ((enter Closed (First.view s.first.encode (fun _ => none))
        (First.schedule.ambiguous s.first.encode (fun _ => none))).reduce claim m.entryValues).replay
        (slice l (.first a)) = some (Folding.start (s := First.shape) claim points m.entryValues) := by
      change ((slice l (.first a)).lookup .entry).bind
        (fun p => some (Folding.start (s := First.shape) claim p m.entryValues)) = _
      rw [entry]; rfl
    rw [beginStage]
    exact hx
  · exact link_ok (l := l) (atKey (.second a b)) (slice l (.second a b)) (fun v r => pass_key l (.second a b) v r)
      _ (n := 4) 0 rfl _ _ _ _ _ firstCode start₂ hy
  · exact link_ok (l := l) (atKey (.third a b c)) (slice l (.third a b c)) (fun v r => pass_key l (.third a b c) v r)
      _ (n := 4) 1 rfl _ _ _ _ _ secondCode start₃ hz

theorem stages_ok {a b c : Stamp} {points : Pins GF128 First.shape}
    {claim : Claim} {m : Stages} {result : Exits}
    (entry : (slice l (.first a)).lookup .entry = some points)
    (ok : Pass l (verifyStages a b c points claim m) result) :
    ∃ x y z, let t := m.transcript a b c claim x y z
             t.accepts Setup.standard l ∧
               (Terminal.reconstruct z m.last.1).map t.exits = some result :=
  stages_ok_for Setup.standard
    (funext fun t => funext fun i => encode_eq (s := First.schedule) (by decide) (by decide) t i)
    (funext fun t => funext fun i => encode_eq (s := Second.schedule) (by decide) (by decide) t i)
    entry ok

end Proofs
end Ironwood.Boundary
