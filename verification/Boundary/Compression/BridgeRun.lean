import Boundary.Compression.BridgeProgram

/-! Replay the complete bridge, including the weight family on a prefix
that may contain just the first CV when a mask trial is queried. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Ironwood.Inner
open Ironwood.Composition (Plan Response)
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6500

variable {g : Context} {b : Block} {P : Channel.Table → Prop}

theorem Trail.read {n : ℕ} {R : Type} (a : Family n R)
    {next : ∀ b, Composition.Answer (a.input b) → Flow}
    (pos : Trail g b.1 (a.ask g.stamp g.pin next) P)
    (seen : Logged g b n)
    (name : ∀ f, P f → Bridge.Names f (a.input b) b)
    {y : Composition.Answer (a.input b)} (val : a.value g.table b = y) :
    (Ironwood.Outer.Family.slice g.ideal (.bridge g.stamp g.pin)).lookup (a.input b) = some y ∧
    Trail g (Bridge.resume g.table b) (next b y) (extend P g.table b) := by
  subst y
  rw [Ironwood.Outer.Family.lookup]
  exact pos.bridge a seen name

theorem read_pair (f : Channel.Table) (b : Block) (x y : GF128) :
    pair (Bridge.mix f b x y) = (x,y) := by
  simp [pair,scalar,Bridge.mix,Bridge.pair,Verifier.Recovery.value]

theorem read_scalar (f : Channel.Table) (b : Block) (mu : GF128) (i : UInt32) :
    scalar (Bridge.mask f b mu i) = mu := by
  simp [scalar,Bridge.mask,Bridge.last,Verifier.Recovery.value]

theorem read_nonce (f : Channel.Table) (b : Block) (mu : GF128) (i : UInt32) :
    nonce (Bridge.mask f b mu i) = i := by
  change UInt32.ofBitVec (((i.toBitVec.setWidth 64 ++ (0 : BitVec 64)).extractLsb' 64 64).setWidth 32) = i
  rw [BitVec.extractLsb'_append_eq_left,BitVec.setWidth_setWidth_of_le _ (by decide)]
  rfl

variable (g b) (v : Composition.Batch) (i : UInt32) (alpha : GF128)

def joined := Bridge.mix g.table b v.response.x v.response.y
def array := Bridge.weights g.table (joined g b v)
def trialKey := Bridge.trialFamily g.table b v i

structure BridgeReads : Prop where
  origin : v.response.plan.origin = label b
  response : Logged g b 0
  u : (Bridge.responseSplit (stream g.table b 0)).1 = v.response.u
  nonzero : v.response.u ≠ 0
  mix : Logged g (joined g b v) 0
  ad : (Bridge.mixingSplit (stream g.table (joined g b v) 0)).1 = (v.a,v.d)
  weights : Logged g (array g b v) 674
  place : Weights.place (Bridge.weightsSplit (stream g.table (array g b v) 674)).1 = v.weights
  trial : Logged g (trialKey g b v i) 0
  passed : (Bridge.alphaSplit (stream g.table (trialKey g b v i) 0)).1 = (0,alpha)
  valid : alpha ≠ 0

def history := Ironwood.Outer.Family.slice g.ideal (.bridge g.stamp g.pin)

structure BridgePlayed : Prop where
  response : (history g).lookup (.respond v.response.plan) = some v.response.u
  mix : (history g).lookup (.mix v.response) = some (v.a,v.d)
  weights : (history g).lookup (.weights (label (array g b v))) =
    some (Bridge.weightsSplit (stream g.table (array g b v) 674)).1
  mask : (history g).lookup (.mask v i) = some (0,alpha)

variable {g b v i alpha}

theorem bridge_name {f : Channel.Table} (origin : v.response.plan.origin = label b)
    (eq : extend (extend (extend (fun _ => True) g.table b) g.table (joined g b v))
      g.table (array g b v) f) :
    Bridge.Names f (.mask v i) (trialKey g b v i) := by
  have j : Bridge.mix f b v.response.x v.response.y = joined g b v :=
    Prod.ext eq.1.1.2 rfl
  have w : Bridge.weights f (joined g b v) = array g b v :=
    Prod.ext eq.1.2 rfl
  have h := Bridge.Names.alpha (f := f) v b i origin
  rw [Bridge.trialFamily,j,w] at h
  have q : Bridge.mask f (array g b v) v.mu i = trialKey g b v i :=
    Prod.ext eq.2 rfl
  rwa [q] at h

theorem BridgeReads.replays (r : BridgeReads g b v i alpha)
    {d : Draft} {k : Continue} (plan : d (label b) = v.response.plan)
    (pos : Live g b.1 (bridge g.stamp g.pin k d)) :
    BridgePlayed g b v i alpha ∧
    Live g (Bridge.resume g.table (trialKey g b v i)) (k v alpha) := by
  unfold bridge at pos
  have origin := r.origin
  obtain ⟨hu,step⟩ := pos.trail.read (b := b) (Flow.response d) r.response
    (fun f _ => Bridge.Names.response _ _ (plan.symm ▸ origin)) r.u
  change (history g).lookup (.respond (d (label b))) = some v.response.u at hu
  rw [plan] at hu
  erw [ite_eq_right r.nonzero,plan] at step
  have answered_eq : answered v.response.plan v.response.u (joined g b v) = v.response := by
    unfold answered joined
    rw [read_pair]
  obtain ⟨hm,next⟩ := step.read (b := joined g b v) (mixing v.response.plan v.response.u) r.mix
    (by
      intro f prior
      change Bridge.Names f (.mix (answered _ _ _)) _
      rw [answered_eq]
      have h := Bridge.Names.mixing (f := f) v.response b origin
      exact (show Bridge.mix f b v.response.x v.response.y = joined g b v from
        Prod.ext prior.2 rfl) ▸ h) r.ad
  change (history g).lookup (.mix (answered _ _ _)) = some (v.a,v.d) at hm
  erw [answered_eq] at hm next
  obtain ⟨hw,trial⟩ := next.read (b := array g b v) Flow.weights r.weights
    (fun _ _ => Bridge.Names.array _) rfl
  let w := (Bridge.weightsSplit (stream g.table (array g b v) 674)).1
  have fit : batch v.response (v.a,v.d) w (trialKey g b v i) = v := by
    unfold batch trialKey Bridge.trialFamily w
    rw [read_scalar,r.place]
  have n : nonce (trialKey g b v i) = i := read_nonce ..
  obtain ⟨ha,done⟩ := trial.read (b := trialKey g b v i) (masking v.response (v.a,v.d) w)
    r.trial (by
      intro f prior
      change Bridge.Names f (.mask (batch _ _ _ _) (nonce _)) _
      rw [fit,n]
      exact bridge_name origin prior) r.passed
  change (history g).lookup (.mask (batch _ _ _ _) (nonce _)) = some (0,alpha) at ha
  rw [fit,n] at ha
  erw [ite_eq_left ⟨rfl,r.valid⟩,fit] at done
  exact ⟨⟨hu,hm,hw,ha⟩,done.live⟩

end Ironwood.Boundary.Simulator.Flow
