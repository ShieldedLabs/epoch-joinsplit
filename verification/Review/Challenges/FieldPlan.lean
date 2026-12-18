import Review.Challenges.Carry

/-! Specialize the fold and transfer identities to the three stages of
Recovery. No rank, release or nonzero-challenge tests are needed here. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Outer Inner Binary Folding
open Privacy.RS Privacy.RS.Concrete Privacy.RS.Query
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

variable (o : Query.Sender) (c : Concrete.Claim) (z : Draws OOD.count)

/-- Prepare one plan for all three stages. Each transfer consumes the
previous stage's form and the corresponding part of that same plan. -/
def fieldStages (codes : Online.Setup) : Stage S₁ × Stage S₂ × Stage S₃ :=
  let base := o.withCodes c codes.first codes.second
  let p := prepare base z
  let b := base (Draws.ordinary z)
  let q := Running.transfer o.first c.lhs p.first (Link.splitColumn F 4 12)
  let r := Running.transfer o.second q p.second (Link.splitColumn F 5 7)
  (⟨p.first,Plan.start,o.first,c.lhs,Draws.alpha z,Draws.weights z,⟨p,0,.first⟩,rfl,
    fun i => Query.Sender.installed (p := b) .first _ _ 3 i (by fin_cases i <;> rfl)⟩,
   ⟨p.second,p.middle,o.second,q,Draws.alpha z,Draws.weights z,⟨p,4,.second⟩,rfl,
    fun i => Query.Sender.installed (p := b) .second _ _ 7 i (by fin_cases i <;> rfl)⟩,
   ⟨p.third,p.last,o.third,r,Draws.alpha z,Draws.weights z,⟨p,8,.third⟩,rfl,
    fun i => Query.Sender.installed (p := b) .third _ _ 12 i (by fin_cases i <;> rfl)⟩)

def first (codes : Online.Setup := Online.Setup.standard) := (fieldStages o c z codes).1
def second (codes : Online.Setup := Online.Setup.standard) := (fieldStages o c z codes).2.1
def third (codes : Online.Setup := Online.Setup.standard) := (fieldStages o c z codes).2.2

section
variable {s : Schedule} {D : Type} (O : D → Type) (a : Stage s)
  (input : Binary.Sum F s.shape.m s.shape.depth) (d : Disclosure s) (u : Attempts s)

def render :=
  play O a d u _ le_rfl (start input a.c.anchors d.2.1) Fin.elim0

def Ready := input.quadratic = 0 ∧
  input.linear = Running.vector a.q + a.α • a.t (scatter a.mask)

variable (ids : List (Nonce s.shape)) (w : Composition.Word)

def Sent (out : Transcript O s s.shape.depth) :=
  Trace (Sender.rounds O ids s.shape.depth
    (start input a.c.anchors (fun j => eval (a.c.anchors j) (a.t w))) (a.t w)).run
    out.log (some ⟨out.message,out.exit,Running.out a.c a.t w⟩)

theorem stageTrace (ready : Ready a input) (valid : ∀ i, (u i).Valid ids) :
    let out := render O a input (disclose a.c a.t w) u
    Sent O a input ids w out := by
  have h := reconstruct O a u ids valid w _ le_rfl _ _
    (beginStage a input ready.1 ready.2 (disclose a.c a.t w).2.1)
  rw [a.top] at h
  exact h

/-- The sender omits lane zero. Its replacement at either link is the
folded value of the sampled leaf. -/
def values := fun j => linkLane a.c 0 (d.1 j)

theorem values_eq (depth : s.shape.depth = 4)
    (code : ∀ u i, Boundary.encode u i.val = a.c.code.encode u i) :
    values a (disclose a.c a.t w) =
      fun j => Boundary.encode (Running.out a.c a.t w Fin.elim0) (a.c.sample j).val := by
  funext j
  rw [code,values,Offline.readLink]
  obtain ⟨p,k,stage⟩ := a.stage
  generalize a.c = coins, a.t = t at *
  cases stage with
  | first => exact Offline.combineFour _ _ _ _
  | second => exact Offline.combineFour _ _ _ _
  | third => contradiction

variable (out : Transcript O s s.shape.depth) {b : Shape}

def link (layout : Sender.Split s b)
    (enc : s.Column F → s.Position → F := fun v k => Boundary.encode v k.val) :=
  Boundary.carry (s := s) (b := b) enc
    layout.symm out.exit a.c.sample (values a d) (mix a out.exit out.mix)

def opening (tree : OuterProof.Tree s.logN) : Commitment.Opening F s :=
  ⟨fun j i => d.1 j i.val,tree.prune (fun j => (a.c.sample j).val) 0⟩

theorem opening_eq (tree : OuterProof.Tree s.logN)
    (fits : s.shape.m ≤ s.logN) (small : s.logN ≤ 64)
    (code : a.c.code = Outer.RS.Additive.code (s := s) (Outer.RS.domain s small) fits) :
    opening a (disclose a.c a.t w) tree =
      OuterProof.reveal (OuterProof.encoded s (a.t w)) tree a.c.sample := by
  unfold opening OuterProof.reveal
  congr 1
  funext j i
  rw [OuterProof.disclosed fits small a.c a.t w code j]

theorem renderAligned (ready : Ready a input) :
    let out := render O a input d u
    Aligned a (Nat.zero_le _) out.exit out.mix :=
  exitAligned O a d u _ le_rfl _ _ (beginStage a input ready.1 ready.2 d.2.1)

end

abbrev Outside (s t : Schedule) :=
  Link.Result (F := F) (I := s.Position) (a := s.shape) (b := t.shape)
    (j := s.queries) Routes.Closed

def initial (mu : F) : Boundary.Claim :=
  ⟨0,(o.plan c z).first.coeff ⟨3,by decide⟩,c.rhs + Draws.alpha z * mu⟩

theorem firstReady (mu : F) (codes : Online.Setup := Online.Setup.standard) :
    Ready (first o c z codes) (initial o c z mu) := by
  let a := first o c z codes
  refine ⟨rfl,?_⟩
  have top : Running.run a.r a.c.fresh a.q S₁.shape.depth le_rfl = a.q :=
    Nat.decreasingInduction_self ..
  exact (a.installed ⟨3,by decide⟩).trans
    (congrArg₂ (· + ·) (congrArg Running.vector top)
      (congrArg (fun t => a.α • t (scatter a.mask)) a.top))

theorem secondReadyFor (codes : Online.Setup) (enc : S₁.Column F → S₁.Position → F)
    (eq : ∀ u i, enc u i = codes.first.encode u i)
    (q : Boundary.Claim) (ready : Ready (first o c z codes) q)
    (d : Disclosure S₁) (u : Attempts S₁) :
    Ready (second o c z codes) (link Routes.Closed (first o c z codes) d
      (render Routes.Closed (first o c z codes) q d u) (b := Second.shape) (Link.splitColumn F 4 12) enc) :=
  ⟨rfl,(renderAligned Routes.Closed _ _ d u ready).carry (enc := enc) (b := Second.shape)
    (Link.splitColumn F 4 12) (Running.split_dot (n := 4) (m := 12))
    eq (values (first o c z codes) d)⟩

theorem thirdReadyFor (codes : Online.Setup) (enc : S₂.Column F → S₂.Position → F)
    (eq : ∀ u i, enc u i = codes.second.encode u i)
    (q : Binary.Sum F S₂.shape.m S₂.shape.depth)
    (ready : Ready (second o c z codes) q) (d : Disclosure S₂) (v : Attempts S₂) :
    Ready (third o c z codes) (link (Outside S₁ S₂) (second o c z codes) d
      (render (Outside S₁ S₂) (second o c z codes) q d v) (b := Third.shape) (Link.splitColumn F 5 7) enc) :=
  ⟨rfl,(renderAligned (Outside S₁ S₂) _ _ d v ready).carry (enc := enc) (b := Third.shape)
    (Link.splitColumn F 5 7) (Running.split_dot (n := 5) (m := 7))
    eq (values (second o c z codes) d)⟩

theorem secondReady (q : Boundary.Claim) (ready : Ready (first o c z) q)
    (d : Disclosure S₁) (u : Attempts S₁) :
    Ready (second o c z) (link Routes.Closed (first o c z) d
      (render Routes.Closed (first o c z) q d u) (b := Second.shape) (Link.splitColumn F 4 12)) :=
  secondReadyFor o c z Online.Setup.standard (fun v k => Boundary.encode v k.val)
    (Boundary.encode_eq (s := S₁) (by decide) (by decide)) q ready d u

theorem thirdReady (q : Binary.Sum F S₂.shape.m S₂.shape.depth)
    (ready : Ready (second o c z) q) (d : Disclosure S₂) (v : Attempts S₂) :
    Ready (third o c z) (link (Outside S₁ S₂) (second o c z) d
      (render (Outside S₁ S₂) (second o c z) q d v) (b := Third.shape) (Link.splitColumn F 5 7)) :=
  thirdReadyFor o c z Online.Setup.standard (fun v k => Boundary.encode v k.val)
    (Boundary.encode_eq (s := S₂) (by decide) (by decide)) q ready d v

variable (u : Attempts S₁) (v : Attempts S₂) (r : Attempts S₃)

/-- The public replay uses just the view at the chosen plan. The exit
batch of each stage supplies the link weights for the next. -/
def sequence (d : Concrete.View) :=
  let a := render Routes.Closed (first o c z) (initial o c z d.1) d.2.1 u
  let q := link Routes.Closed (first o c z) d.2.1 a (b := Second.shape) (Link.splitColumn F 4 12)
  let b := render (Outside S₁ S₂) (second o c z) q d.2.2.1 v
  let f := link (Outside S₁ S₂) (second o c z) d.2.2.1 b (b := Third.shape) (Link.splitColumn F 5 7)
  let e := render (Outside S₂ S₃) (third o c z) f d.2.2.2.1 r
  (a,b,e)

theorem folds (ids : OuterProof.Trials) (w : Composition.Word)
    (one : ∀ i, (u i).Valid ids.first) (two : ∀ i, (v i).Valid ids.second)
    (three : ∀ i, (r i).Valid ids.third) :
    let d := (o.plan c z).view w
    let out := sequence o c z u v r d
    let q := link Routes.Closed (first o c z) d.2.1 out.1 (b := Second.shape) (Link.splitColumn F 4 12)
    let f := link (Outside S₁ S₂) (second o c z) d.2.2.1 out.2.1 (b := Third.shape) (Link.splitColumn F 5 7)
    Sent Routes.Closed (first o c z) (initial o c z d.1) ids.first w out.1 ∧
    Sent (Outside S₁ S₂) (second o c z) q ids.second w out.2.1 ∧
    Sent (Outside S₂ S₃) (third o c z) f ids.third w out.2.2 ∧
    Link.splitColumn F 4 12 (Running.out (o.plan c z).first Plan.start w) = (o.plan c z).middle w ∧
    Link.splitColumn F 5 7 (Running.out (o.plan c z).second (o.plan c z).middle w) = (o.plan c z).last w ∧
    Running.out (o.plan c z).third (o.plan c z).last w = d.2.2.2.2 := by
  intro d out q f
  have start := firstReady o c z d.1
  have ready : Ready (second o c z) q := secondReady o c z _ start _ u
  have final : Ready (third o c z) f := thirdReady o c z q ready _ v
  exact ⟨stageTrace Routes.Closed _ _ u ids.first w start one,
    stageTrace (Outside S₁ S₂) _ q v ids.second w ready two,
    stageTrace (Outside S₂ S₃) _ f r ids.third w final three,rfl,rfl,rfl⟩

end Review.Fields
