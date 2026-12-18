import Review.Challenges.FieldLinks
import Review.Commitment.RawPrivacy

/-! Pointwise agreement for a successful attempt. Insert the three raw
commitment traces where the sender hashes. All remaining keys, answers
and proof fields are computed from the public view and the work tapes. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Outer Inner Binary Folding Boundary
open Privacy.RS Privacy.RS.Concrete Privacy.RS.Query
open OuterProof (Tree Trials)
open Commitment
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

section
variable {A : Type}

def liftLog (k : Online.Context) (l : Log (Online.Reply k)) : Online.Log :=
  l.map fun e => ⟨⟨k,e.input⟩,e.output⟩

theorem Trace.localCall (k : Online.Context) {p : Check (Online.Reply k) A}
    {l : Log (Online.Reply k)} {a : A} (h : Trace p.run l (some a)) :
    Trace (atKey k p).run (liftLog k l) (some a) := by
  change Trace (scope k p.run) _ _
  generalize p.run = g at *
  generalize some a = y at *
  induction h with
  | done => exact .done _
  | ask i f z _ ih => exact Trace.ask (O := Online.Oracle) ⟨k,i⟩ _ z ih

theorem Trace.use {p : Algo Online.Oracle A} {l : Online.Log} {a : A}
    (h : Trace p l a) : Trace (Check.useAlgo p).run l (some a) := by
  simpa only [List.append_nil,Check.useAlgo] using h.chain (fun y => .done (some y)) (.done _)

/-- The path records repeated calls too. The fixed table always returns
the same answer, even across different commitments. -/
def rawCalls (oracle : Raw.Oracle) : Algo FiatShamir.Blake3.Answer A → Online.Log
  | .done _ => []
  | .query k next => ⟨⟨.raw,k⟩,oracle k⟩ :: rawCalls oracle (next (oracle k))

theorem rawPath (oracle : Raw.Oracle) (p : Algo FiatShamir.Blake3.Answer A) :
    Trace (scope .raw p) (rawCalls oracle p) (Raw.eval oracle p) := by
  induction p with
  | done => exact .done _
  | query k _ ih => exact Trace.ask (O := Online.Oracle) ⟨.raw,k⟩ _ (oracle k) (ih _)

end

abbrev Output :=
  Transcript Routes.Closed S₁ S₁.shape.depth ×
  Transcript (Outside S₁ S₂) S₂ S₂.shape.depth ×
  Transcript (Outside S₂ S₃) S₃ S₃.shape.depth

structure Links (out : Output) where
  pos₁ : Sampling S₁
  pos₂ : Sampling S₂
  pos₃ : Sampling S₃
  aux₁ : Link.Tape
  aux₂ : Link.Tape
  aux₃ : Link.Tape
  mix₁ : SearchTape Link.Trial (2^13) (Link.Index out.1.exit S₁.queries → F)
  mix₂ : SearchTape Link.Trial (2^13) (Link.Index out.2.1.exit S₂.queries → F)

structure Released (out : Output) (t : Links out) (ids : List Link.Trial) : Prop where
  sample₁ : t.pos₁.Valid ids
  sample₂ : t.pos₂.Valid ids
  sample₃ : t.pos₃.Valid ids
  weights₁ : t.mix₁.Valid ids
  weights₂ : t.mix₂.Valid ids
  left : Drift.Projection.coefficient out.1.exit.path ≠ 0
  right : Drift.Projection.coefficient out.2.1.exit.path ≠ 0
  terminal : Terminal.regular out.2.2.exit ∧ Drift.Projection.coefficient out.2.2.exit.path ≠ 0

variable (o : Query.Sender) (c : Concrete.Claim) (z : Draws OOD.count)
  (a : Online.Stamp) (tree : Tree S₁.logN) (middle : Tree S₂.logN) (last : Tree S₃.logN)
  (d : Concrete.View) (out : Output) (t : Links out)

/-- Assemble the high-level proof from the public plan, cached trees,
field disclosure and successful work tapes. -/
def proof (codes : Online.Setup := Online.Setup.standard) : OuterProof.Proof :=
  ⟨{a with root := middle.digest},{a with root := last.digest},
    ⟨d.2.1.2.1,out.1.message,
      ((d.2.2.1.2.1,t.pos₁.winner,t.mix₁.winner,()),out.2.1.message),
      ((d.2.2.2.1.2.1,t.pos₂.winner,t.mix₂.winner,()),out.2.2.message),
      ((Terminal.split d.2.2.2.2).2,t.pos₃.winner),
      ⟨opening (first o c z codes) d.2.1 tree,values (first o c z codes) d.2.1⟩,
      ⟨opening (second o c z codes) d.2.2.1 middle,values (second o c z codes) d.2.2.1⟩,
      opening (third o c z codes) d.2.2.2.1 last⟩⟩

def calls (l₁ l₂ l₃ : Online.Log)
    (codes : Online.Setup := Online.Setup.standard) : Online.Log :=
  let b := {a with root := middle.digest}
  let e := {a with root := last.digest}
  let p := prepare (o.withCodes c codes.first codes.second) z
  let l := history out.2.1 t.pos₁ t.aux₁ (out.1.exit,⟨p.second.anchors,d.2.2.1.2.1⟩)
    o.samples.1 (mix (first o c z codes) out.1.exit out.1.mix) t.mix₁
  let r := history out.2.2 t.pos₂ t.aux₂ (out.2.1.exit,⟨p.third.anchors,d.2.2.2.1.2.1⟩)
    o.samples.2.1 (mix (second o c z codes) out.2.1.exit out.2.1.mix) t.mix₂
  let endLog := finalLog out.2.2.exit t.pos₃ t.aux₃ o.samples.2.2 d.2.2.2.2
  l₁ ++ (liftLog (.first a) (⟨.entry,p.first.anchors⟩ :: out.1.log) ++ (l₂ ++ (liftLog (.second a b) l ++
    (l₃ ++ (liftLog (.third a b e) r ++ liftLog (.terminal a b e) endLog)))))

theorem agreement (oracle : Raw.Oracle) (ids : Trials) (w : Composition.Word)
    (claim : Online.Stamp → Online.EntryPin → Boundary.Claim)
    (publicInput : Security.Public) (id : FiatShamir.Blake3.Digest)
    (u : Attempts S₁) (v : Attempts S₂) (r : Attempts S₃)
    (one : ∀ i, (u i).Valid ids.first) (two : ∀ i, (v i).Valid ids.second)
    (three : ∀ i, (r i).Valid ids.third) :
    let p := (o.plan c z).tape
    let h₁ := Forest.realTree p.first w LaneCodec.first
    let h₂ := Forest.realTree p.middle w LaneCodec.second
    let h₃ := Forest.realTree p.last w LaneCodec.third
    let tree := Raw.eval oracle h₁
    let middle := Raw.eval oracle h₂
    let last := Raw.eval oracle h₃
    let a := Reference.stamp publicInput ⟨id,tree.digest⟩
    let d := (o.plan c z).view w
    let out := sequence o c z u v r d
    let pin : Online.EntryPin := ⟨(o.plan c z).first.anchors,d.2.1.2.1⟩
    claim a pin = initial o c z d.1 →
    ∀ t : Links out, Released out t ids.link →
    Trace (OuterProof.prove ids w claim publicInput id).run
      (calls o c z a middle last d out t (rawCalls oracle h₁) (rawCalls oracle h₂) (rawCalls oracle h₃))
      (some (⟨a,claim a pin⟩,proof o c z a tree middle last d out t)) := by
  intro p g₁ g₂ g₃ tree middle last a d out pin eq t ok
  obtain ⟨left,mid,right⟩ := Forest.commitments o c w z
  have raw₁ := rawPath oracle g₁
  have raw₂ := rawPath oracle g₂
  have raw₃ := rawPath oracle g₃
  erw [left] at raw₁
  erw [mid] at raw₂
  erw [right] at raw₃
  let b := {a with root := middle.digest}
  let e := {a with root := last.digest}
  obtain ⟨h₁,h₂,h₃,col₁,col₂,_⟩ := Fields.folds o c z u v r ids w one two three
  have entry := (enter w o c z a claim ids.first out.1 _ eq h₁).localCall (.first a)
  have secondCall := (follow w (first o c z) (second o c z) out.1 out.2.1 t.pos₁ t.aux₁ t.mix₁
    (Link.splitColumn F 4 12) tree ids.link ids.second rfl (by decide) (by decide) rfl
    col₁ ok.left ok.sample₁ ok.weights₁ h₂).localCall (.second a b)
  have thirdCall := (follow w (second o c z) (third o c z) out.2.1 out.2.2 t.pos₂ t.aux₂ t.mix₂
    (Link.splitColumn F 5 7) middle ids.link ids.third rfl (by decide) (by decide) rfl
    col₂ ok.right ok.sample₂ ok.weights₂ h₃).localCall (.third a b e)
  have endCall := (finish w o c z out.2.2 last ids.link t.pos₃ t.aux₃ ok.sample₃
    ok.terminal).localCall (.terminal a b e)
  rw [OuterProof.prove]
  refine raw₁.use.bind _ ?_
  refine entry.bind _ ?_
  refine Trace.finish (a := proof o c z a tree middle last d out t) ?_ _
  refine raw₂.use.bind _ ?_
  refine secondCall.bind _ ?_
  refine raw₃.use.bind _ ?_
  refine thirdCall.bind _ ?_
  exact endCall.finish _

end Review.Fields
