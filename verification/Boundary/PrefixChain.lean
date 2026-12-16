import Boundary.EngineRun

/-! The chaining value at the first outer fold is determined by 54
counter-zero reads. This projection is for extraction on successful
reader runs. It does not change the verifier or its oracle transcript. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Chain
open DriftLab Security Ironwood.Inner Ironwood.Privacy
open Verifier.Recovery (Frame)
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

abbrev Step := Chunk × BitVec 32

def absorb (b : Chunk) : Step := (b,16)
def squeeze (b : Chunk) : Step := (b,24)
def tagged (xs : List GF128) (i : UInt16) : Step :=
  squeeze (Channel.tagged (Entry.fields xs) (i.toBitVec.setWidth 64))

def run (f : Channel.Table) (d : Digest) (xs : List Step) :=
  xs.foldl (fun cv b => (f (cv,b.1,0,64,b.2)).1) d

theorem append (f : Channel.Table) (d : Digest) (xs ys : List Step) :
    run f d (xs ++ ys) = run f (run f d xs) ys := List.foldl_append

def entry (x : Public) (a : Frame) : List Step :=
  let h := Header.blocks x a.root
  [absorb (h 0),absorb (h 1),absorb (h 2),squeeze (h 3),
   squeeze (Entry.lastBlock a.answers (Entry.nonce a))]

def sums (ns : Tagged.Nonces) : (n : ℕ) → Sequence.Msg n → List Step
  | 0,_ => []
  | n+1,m => tagged [m.1.1,m.1.2] (ns n) :: sums ns n m.2

def switches (ns : Tagged.Nonces) : (n : ℕ) → Messages GF128 n → List Step
  | 0,_ => []
  | n+1,m => tagged [m.1] (ns n) :: switches ns n m.2

def middle (a : Frame) :=
  let c := Tagged.pads a
  (List.ofFn (chunks c.skip)).map absorb ++
    [tagged [c.skip 60,c.skip 61,c.skip 62] (a.nonces 1)] ++
    sums (Tagged.steps a.nonces) 21 c.rounds ++ [tagged [c.a,c.b] (a.nonces 23)] ++
    switches (Tagged.switches a.nonces) 7 c.frob

def bridge (a : Frame) :=
  [squeeze (Channel.pack []),squeeze (Bridge.pair (Verifier.Recovery.value a.x) (Verifier.Recovery.value a.y)),
   squeeze (Channel.pack []),squeeze (Bridge.last (Verifier.Recovery.value a.mu) (a.nonce.toBitVec.setWidth 64))]

def instructions (x : Public) (a : Frame) := entry x a ++ middle a ++ bridge a

theorem length (x : Public) (a : Frame) : (instructions x a).length = 54 := by
  simp only [instructions,middle,List.length_append,List.length_map,List.length_ofFn]
  rfl

variable (f : Channel.Table)

theorem entry_eq (d : Digest) (x : Public) (a : Frame) :
    run f d (entry x a) = Bridge.resume f (Front.child d x a f) := rfl

theorem absorb_eq (d : Digest) (n : ℕ) (w : Fin n → Chunk) :
    run f d ((List.ofFn w).map absorb) = (absorbPath f n d w).1 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,absorbPath]
    exact ih _ (Fin.tail w)

private theorem sample_eq (s : Stage) (t : Channel.State) (i : UInt16) {d r}
    (read : Forward.sample f s t i = some (d,r)) :
    run f t.cv [squeeze (Channel.tagged t.pending (i.toBitVec.setWidth 64))] = d := by
  unfold Forward.sample at read
  dsimp only at read
  split at read
  · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj read)
    rw [Tagged.block,Channel.block,ite_eq_left (by cases s <;> simp [Stage.bits])]
    rfl
  · contradiction

private theorem sums_eq (ns : Tagged.Nonces) (n : ℕ) (cv : Digest) (m : Sequence.Msg n)
    (y : Fin n → GF128) {out r} (read : Forward.sc f ns n cv m y = some (out,r)) :
    run f cv (sums ns n m) = out := by
  induction n generalizing cv out r with
  | zero => exact (Prod.mk.inj (Option.some.inj read)).1
  | succ n ih =>
    rw [Forward.sc,Forward.seq,Option.bind_eq_some_iff] at read
    obtain ⟨⟨d,u⟩,first,rest⟩ := read
    dsimp only at rest
    split at rest
    · rw [Forward.seq,Option.bind_eq_some_iff] at rest
      obtain ⟨⟨o,v⟩,more,last⟩ := rest
      rw [sums,← List.singleton_append,append]
      exact (congrArg (fun c => run f c (sums ns n m.2)) (sample_eq f _ _ _ first)).trans
        ((ih d m.2 (Fin.tail y) more).trans (Prod.mk.inj (Option.some.inj last)).1)
    · contradiction

private theorem switches_eq (ns : Tagged.Nonces) (n : ℕ) (cv : Digest) (m : Messages GF128 n)
    {out r} (read : Forward.fb f ns n cv m = some (out,r)) :
    run f cv (switches ns n m) = out := by
  induction n generalizing cv out r with
  | zero => exact (Prod.mk.inj (Option.some.inj read)).1
  | succ n ih =>
    rw [Forward.fb,Forward.seq,Option.bind_eq_some_iff] at read
    obtain ⟨⟨d,u⟩,first,rest⟩ := read
    rw [Forward.seq,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨o,v⟩,more,last⟩ := rest
    rw [switches,← List.singleton_append,append]
    exact (congrArg (fun c => run f c (switches ns n m.2)) (sample_eq f _ _ _ first)).trans
      ((ih d m.2 more).trans (Prod.mk.inj (Option.some.inj last)).1)

attribute [local irreducible] run Forward.sample Forward.sc Forward.fb

private theorem seq_eq {A B : Type} {a : Forward.Result A} {g : Digest → A → Forward.Result B}
    {xs ys : List Step} {cv out : Digest} {w : B}
    (read : Forward.seq a g = some (out,w))
    (head : ∀ d v, a = some (d,v) → run f cv xs = d)
    (tail : ∀ d v, g d v = some (out,w) → run f d ys = out) :
    run f cv (xs ++ ys) = out := by
  obtain ⟨⟨d,v⟩,h,k⟩ := Option.bind_eq_some_iff.mp read
  rw [append,head d v h,tail d v k]

private theorem skip_eq (a : Frame) (cv : Digest) :
    run f cv ((List.ofFn (chunks (Tagged.pads a).skip)).map absorb) =
      (beforeSkip f cv (Tagged.pads a).skip).1 := absorb_eq f cv _ _

theorem middle_eq (a : Frame) (cv : Digest) (high : Entry.High) {out t}
    (read : Forward.body f a cv high = some (out,t)) : run f cv (middle a) = out := by
  unfold Forward.body Forward.decode at read
  dsimp only at read
  simp only [middle,List.append_assoc]
  rw [append,skip_eq]
  generalize beforeSkip f cv (Tagged.pads a).skip = path at read ⊢
  refine seq_eq f read (fun _ _ h => sample_eq f _ _ _ h) ?_
  intro d z rest
  split at rest
  · refine seq_eq f rest (fun _ _ h => sums_eq f _ _ _ _ _ h) ?_
    intro e ys mixed
    refine seq_eq f mixed (fun _ _ h => sample_eq f _ _ _ h) ?_
    intro j mix final
    obtain ⟨⟨w,rho⟩,switch,last⟩ := Option.bind_eq_some_iff.mp final
    exact (switches_eq f _ _ _ _ switch).trans (Prod.mk.inj (Option.some.inj last)).1
  · contradiction

attribute [local semireducible] run

theorem through_bridge (d : Digest) (x : Public) (a : Frame) (I : Composition.Circuit)
    {cv t} (read : Forward.body f a (Bridge.resume f (Front.child d x a f))
      (Front.high d x a f) = some (cv,t)) :
    run f d (instructions x a) =
      Bridge.resume f (Crossing.trial (Front.input a I cv t) f) := by
  rw [instructions,append,append,entry_eq,middle_eq f _ _ _ read]
  rfl

variable (circ : Public → Composition.Circuit) (d : Digest) (x : Public) (a : Frame)

private theorem planned {state : Machine.State}
    (h : Machine.inner circ f (Machine.entered d x a f) a.ciphertext a.nonces = some state) :
    ∃ cv t, Forward.body f a (Bridge.resume f (Front.child d x a f)) (Front.high d x a f) =
      some (cv,t) ∧ state = Machine.planned d x a f circ cv t := by
  rw [Machine.entered,Machine.inner] at h
  dsimp only at h
  split at h
  · change (Forward.body f a (Bridge.resume f (Front.child d x a f))
      (Front.high d x a f)).map (fun p => Machine.planned d x a f circ p.1 p.2) = some state at h
    obtain ⟨⟨cv,t⟩,read,eq⟩ := Option.map_eq_some_iff.mp h
    exact ⟨cv,t,read,eq.symm⟩
  · contradiction

private theorem ready {cv t u r y v m tag alpha state}
    (resp : Machine.respond f (Machine.planned d x a f circ cv t) = some (u,r))
    (mix : Machine.mix f r a.x a.y = some (y,v,m))
    (mask : Machine.mask f (Machine.weights f m).2 a.mu a.nonce = some (tag,alpha,state)) :
    ∃ batch scalar, state = Machine.State.ready (Machine.initial d x a f)
      (Bridge.resume f (Crossing.trial (Front.input a (circ x) cv t) f)) batch scalar := by
  rw [Machine.planned,Machine.respond,Option.some.injEq] at resp
  obtain ⟨_,rfl⟩ := Prod.mk.inj resp
  rw [Machine.mix,Option.some.injEq] at mix
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Prod.mk.inj mix).2
  rw [Machine.weights] at mask
  dsimp only at mask
  rw [Machine.mask] at mask
  split at mask
  · contradiction
  · have eq := (Prod.mk.inj (Prod.mk.inj (Option.some.inj mask)).2).2
    exact ⟨_,_,eq.symm⟩

attribute [local irreducible] Machine.inner Machine.respond Machine.mix Machine.weights
  Machine.mask Machine.exit

theorem handoff {finish : Tail} {u : Security.Setup} {π : Proof} {t}
    (read : Verifier.Recovery.verify (Machine.engine d circ f finish u) (Entry.words x) π = some t) :
    ∃ pin batch scalar used z,
      t.exit = Machine.State.done z ∧
      (Table.play f (Raw.program (finish u ⟨x,t.frame.root,pin,run f d (instructions x t.frame),
        batch,scalar,t.frame.tailBytes⟩)) []).2 = some (used,z) := by
  simp only [Verifier.Recovery.verify,bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Machine.engine] at read
  obtain ⟨a,_,en,entry,pl,inner,⟨u',r⟩,resp,_,_,⟨y,v,m⟩,mix,
    ⟨tag,alpha,state⟩,mask,_,_,⟨used,finishState⟩,last,_,_,rfl⟩ := read
  rw [Machine.enter,Machine.unpack,Option.some.injEq] at entry
  subst en
  obtain ⟨cv,tape,seen,rfl⟩ := planned f circ d x a inner
  obtain ⟨batch,scalar,rfl⟩ := ready f circ d x a resp mix mask
  unfold Machine.exit at last
  dsimp only at last
  obtain ⟨⟨n,z⟩,play,eq⟩ := Option.map_eq_some_iff.mp last
  refine ⟨(Machine.initial d x a f).pin,batch,scalar,n,z,(Prod.mk.inj eq).2.symm,?_⟩
  dsimp only
  rw [through_bridge f d x a (circ x) seen]
  exact play

/-- Replay may omit every inner guard and the challenge arrays when
computing this digest. The outer continuation still determines which
other data are needed to recover the paths and terminal values. -/
theorem reader {finish : Tail} {u : Security.Setup} {π : Proof} {l : History}
    {seed : Security.Setup → Digest} {z : Online.Exits}
    (read : (Machine.reader circ finish seed).reader u x π l = some z) :
    ∃ a pin batch scalar used,
      Verifier.Recovery.parse (Entry.words x) π = some a ∧
      (Table.play (Entry.table l) (Raw.program (finish u ⟨x,a.root,pin,
        run (Entry.table l) (seed u) (instructions x a),batch,scalar,a.tailBytes⟩)) []).2 =
        some (used,z) := by
  rw [Driver.reader,Option.bind_eq_bind,Option.bind_eq_some_iff] at read
  obtain ⟨t,h,e⟩ := read
  obtain ⟨pin,batch,scalar,used,r,out,play⟩ := handoff (Entry.table l) circ (seed u) x
    (finish := finish) (u := u) h
  rw [out] at e
  obtain rfl : r = z := Option.some.inj e
  exact ⟨t.frame,pin,batch,scalar,used,(Verifier.Recovery.checked h).1,play⟩

end Ironwood.Boundary.Simulator.Flow.Chain
