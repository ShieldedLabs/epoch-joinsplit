import Review.FieldPlan

/-! Reconstruct the local query histories at the boundaries of the folds.
Position searches also log the auxiliary sampling tape. The tests for
release depend only on the reconstructed exit states. -/
noncomputable section
namespace Review.Fields
open DriftLab Ironwood Outer Inner Binary Folding Boundary
open Privacy.RS Privacy.RS.Concrete Privacy.RS.Query
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

theorem Trace.guard {Q A : Type} {O : Q → Type} {p : Prop} [Decidable p]
    (ok : p) (f : Unit → Check O A) {l : Log O} {a : A}
    (next : Trace (f ()).run l (some a)) :
    Trace (Check.require p >>= f).run l (some a) := by
  have h : Trace (Check.require (O := O) p).run [] (some ()) := by
    simp only [Check.require,ite_eq_left ok]
    exact .done _
  exact h.bind f next

abbrev Sampling (s : Schedule) :=
  SearchTape Link.Trial (2^queryBits) (Query.Sample s × Link.Tape)

variable {s t : Schedule} {D : Type} {O : D → Type} (w : Composition.Word)

def Transcript.result (a : Stage s) (x : Transcript O s s.shape.depth)
    (w : Composition.Word) : Sender.Stage s :=
  ⟨x.message,x.exit,Running.out a.c a.t w⟩

section
variable (a : Stage s) (b : Stage t)
  (x : Transcript O s s.shape.depth) (y : Transcript (Outside s t) t t.shape.depth)
  (pos : Sampling s) (aux : Link.Tape)
  (weights : SearchTape Link.Trial (2^13) (Link.Index x.exit s.queries → F))

def history (pin : Link.Context F s.shape t.shape) (sample : Query.Sample s)
    (v : Link.Index pin.1 s.queries → F) (trials : SearchTape Link.Trial (2^13)
      (Link.Index pin.1 s.queries → F)) : Log (Online.transition s t.shape) :=
  let opened : Link.Opened F s.Position s.shape t.shape s.queries := ⟨pin,pos.winner.1,0,sample⟩
  let picks := pos.log (O := Online.transition s t.shape)
    (fun i => .outside (.positions pin i)) (fun _ => Equiv.refl _) (sample,aux)
  let draw := trials.log (O := Online.transition s t.shape)
    (fun i => .outside (.weights opened i)) (fun _ => Equiv.refl _) v
  ⟨.entry,pin.2.points⟩ :: (picks ++ (draw ++ y.log))

theorem follow (layout : Sender.Split s t.shape) (tree : OuterProof.Tree s.logN)
    (ids : List Link.Trial) (nonces : List (Nonce t.shape))
    (depth : s.shape.depth = 4) (fits : s.shape.m ≤ s.logN) (small : s.logN ≤ 64)
    (code : a.c.code = Outer.RS.Additive.code (s := s) (Outer.RS.domain s small) fits)
    (column : layout (Running.out a.c a.t w) = b.t w)
    (coeff : Commitment.Projection.coefficient x.exit.path ≠ 0)
    (sample : pos.Valid ids) (draw : weights.Valid ids)
    (sent : Sent (Outside s t) b (link O a (disclose a.c a.t w) x (b := t.shape) layout)
      nonces w y) :
    let d := disclose a.c a.t w
    let e := disclose b.c b.t w
    Trace (Sender.next (s := s) (b := t.shape) layout (a.t w) tree (x.result a w) ids nonces).run
      (history y pos aux (x.exit,⟨b.c.anchors,e.2.1⟩) a.c.sample (mix a x.exit x.mix) weights)
      (some ⟨e.2.1,pos.winner,weights.winner,⟨opening a d tree,values a d⟩,y.result b w⟩) := by
  intro d e
  have val : values a d = Sender.values s (x.result a w) a.c.sample :=
    values_eq a w depth (by rw [code]; exact encode_eq fits small)
  have proof : opening a d tree = OuterProof.reveal (OuterProof.encoded s (a.t w)) tree a.c.sample :=
    opening_eq a w tree fits small code
  let pin : Link.Context F s.shape t.shape := (x.exit,⟨b.c.anchors,e.2.1⟩)
  let opened : Link.Opened F s.Position s.shape t.shape s.queries :=
    ⟨pin,pos.winner.1,0,a.c.sample⟩
  have hp := pos.trace (O := Online.transition s t.shape)
    (fun i => .outside (.positions pin i)) (fun _ => Equiv.refl _) (a.c.sample,aux) sample
  have hw := weights.trace (O := Online.transition s t.shape)
    (fun i => .outside (.weights opened i)) (fun _ => Equiv.refl _) (mix a x.exit x.mix) draw
  unfold Sent link at sent
  change values a (disclose a.c a.t w) = _ at val
  rw [val] at sent
  rw [proof,show values a d = _ from val,Sender.next]
  have col : layout (x.result a w).column = b.t w := column
  rw [col]
  refine Trace.guard coeff _ ?_
  refine Trace.ask (O := Online.transition s t.shape) .entry _ b.c.anchors ?_
  refine hp.bind _ ?_
  refine hw.bind _ ?_
  exact sent.finish (fun z => (⟨e.2.1,pos.winner,weights.winner,
    ⟨OuterProof.reveal (OuterProof.encoded s (a.t w)) tree a.c.sample,
      Sender.values s (x.result a w) a.c.sample⟩,z⟩ : Sender.Next s t.shape))

end

variable (o : Query.Sender) (c : Concrete.Claim) (z : Draws OOD.count)

theorem enter (a : Online.Stamp) (claim : Online.Stamp → Online.EntryPin → Boundary.Claim)
    (ids : List (Nonce S₁.shape)) (x : Transcript Routes.Closed S₁ S₁.shape.depth)
    (input : Boundary.Claim)
    (eq : claim a ⟨(o.plan c z).first.anchors,((o.plan c z).view w).2.1.2.1⟩ = input)
    (sent : Sent Routes.Closed (first o c z) input ids w x) :
    let p := o.plan c z
    let pin : Online.EntryPin := ⟨p.first.anchors,(p.view w).2.1.2.1⟩
    Trace (OuterProof.localFirst ids w claim a).run (⟨.entry,p.first.anchors⟩ :: x.log)
      (some (pin,x.result (first o c z) w)) := by
  intro p pin
  subst input
  unfold Sent at sent
  refine Trace.ask (O := Online.Reply (.first a)) .entry _ p.first.anchors ?_
  exact sent.finish (fun r => (pin,r))

def finalLog (x : State F Third.shape 0) (pos : Sampling S₃) (aux : Link.Tape)
    (sample : Query.Sample S₃) (column : Table F 7 0) : Log Sender.EndOracle :=
  let tail := (Terminal.split column).2
  pos.log (O := Sender.EndOracle) (fun i => .inl (x,tail,i)) (fun _ => Equiv.refl _)
    (sample,aux)

theorem finish (x : Transcript (Outside S₂ S₃) S₃ S₃.shape.depth)
    (tree : OuterProof.Tree S₃.logN) (ids : List Link.Trial)
    (pos : Sampling S₃) (aux : Link.Tape) (valid : pos.Valid ids)
    (ready : Terminal.regular x.exit ∧ Commitment.Projection.coefficient x.exit.path ≠ 0) :
    let p := o.plan c z
    let d := p.view w
    Trace (Sender.terminal (p.last w) tree (x.result (third o c z) w) ids).run
      (finalLog x.exit pos aux o.samples.2.2 d.2.2.2.2)
      (some (((Terminal.split d.2.2.2.2).2,pos.winner),opening (third o c z) d.2.2.2.1 tree)) := by
  intro p d
  let tail := (Terminal.split d.2.2.2.2).2
  have proof : opening (third o c z) d.2.2.2.1 tree =
      OuterProof.reveal (OuterProof.encoded S₃ (p.last w)) tree o.samples.2.2 :=
    opening_eq (third o c z) w tree (by decide) (by decide) rfl
  rw [proof,Sender.terminal]
  refine Trace.guard ready _ ?_
  have hp := pos.trace (O := Sender.EndOracle) (fun i => .inl (x.exit,tail,i))
    (fun _ => Equiv.refl _) (o.samples.2.2,aux) valid
  exact hp.finish fun r => ((tail,r.1),OuterProof.reveal (OuterProof.encoded S₃ (p.last w)) tree r.2.1)

end Review.Fields
