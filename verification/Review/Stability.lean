import Review.LinkDraw

/-! Future positions and mixing weights may change the privacy plan.
They cannot change an earlier stage's messages, log or returned column.
The exit mix itself belongs to the next link and is deliberately excluded. -/
noncomputable section
namespace Review.Fields
open DriftLab Ironwood Outer Binary Folding Privacy.RS Privacy.RS.Concrete
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 350000

variable {s : Schedule} {D : Type} (O : D → Type) (w : Composition.Word)
  (a b : Stage s) (u : Attempts s)

private theorem stablePlay (rolls : a.roll = b.roll) (n : ℕ) (h : n ≤ s.shape.depth)
    (x : State F s.shape n) (v z : Fin x.count → F)
    (left : Aligned a h x v) (right : Aligned b h x z)
    (same : atDepth a.t a.c.r n h w = atDepth b.t b.c.r n h w) :
    let l := play O a (disclose a.c a.t w) u n h x v
    let r := play O b (disclose b.c b.t w) u n h x z
    l.message = r.message ∧ l.exit = r.exit ∧ l.log = r.log ∧
      Query.Running.out a.c a.t w = Query.Running.out b.c b.t w := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,same⟩
  | succ n ih =>
    let i : Fin s.shape.depth := ⟨n,h⟩
    obtain ⟨hp,hr,hw⟩ := (show a.c.fresh i = b.c.fresh i ∧ a.c.r i = b.c.r i ∧
        pack (a.r.fresh i) n = pack (b.r.fresh i) n by
      simpa only [Stage.roll,Prod.mk.injEq] using congrFun rolls i)
    have head : header ((disclose a.c a.t w).2.2 i) = header ((disclose b.c b.t w).2.2 i) := by
      exact (left.header w).symm.trans ((congrArg (Wire.header x) same).trans (right.header w))
    have reply : ((disclose a.c a.t w).2.2 i).2.2 = ((disclose b.c b.t w).2.2 i).2.2 := by
      change answer (a.c.fresh i) (atDepth a.t a.c.r (n+1) h w) =
        answer (b.c.fresh i) (atDepth b.t b.c.r (n+1) h w)
      rw [hp,same]
    let g := (header ((disclose b.c b.t w).2.2 i)).packet
    let e := ((disclose b.c b.t w).2.2 i).2.2
    have step := left.advance g e
    dsimp only at step
    dsimp only [i] at hp hr hw head reply
    erw [hp,hr,hw] at step
    have next : atDepth a.t a.c.r n i.isLt.le w = atDepth b.t b.c.r n i.isLt.le w := by
      rw [a.down i,b.down i,same,hr]
    obtain ⟨msg,exit,log,col⟩ := ih i.isLt.le _ _ _ step (right.advance g e) next
    dsimp only [play]
    rw [head,reply,hp,hr,hw]
    exact ⟨congrArg (fun z => (_,z)) msg,exit,congrArg (fun z => _ :: (_ ++ z)) log,col⟩

theorem stable (input : Binary.Sum F s.shape.m s.shape.depth)
    (left : Ready a input) (right : Ready b input)
    (pins : a.c.anchors = b.c.anchors) (rolls : a.roll = b.roll) (same : a.t w = b.t w) :
    let l := render O a input (disclose a.c a.t w) u
    let r := render O b input (disclose b.c b.t w) u
    l.log = r.log ∧ l.result a w = r.result b w := by
  have values : (disclose a.c a.t w).2.1 = (disclose b.c b.t w).2.1 := by
    change (fun j => eval (a.c.anchors j) (a.t w)) = fun j => eval (b.c.anchors j) (b.t w)
    rw [pins,same]
  have la := beginStage a input left.1 left.2 (disclose a.c a.t w).2.1
  have rb := beginStage b input right.1 right.2 (disclose b.c b.t w).2.1
  rw [pins,values] at la
  obtain ⟨msg,exit,log,col⟩ := stablePlay O w a b u rolls _ _ _ _ _ la rb
    (by rw [a.top,b.top,same])
  dsimp only [render,Transcript.result]
  rw [pins,values]
  refine ⟨log,?_⟩
  rw [msg,exit,col]


/-- The public link has exactly the weight slots required by the exit
state. This equivalence lets us sample its weights before the folds. -/
def reindex (s : Schedule) (x : State F s.shape 0) (count : x.count = s.shape.fresh 0) :
    LinkWeights s ≃ (Link.Index x s.queries → F) :=
  Equiv.arrowCongr (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (finCongr count.symm) (Equiv.refl _))) (Equiv.refl _)

private theorem exitMix (d : Disclosure s) (n : ℕ) (h : n ≤ s.shape.depth)
    (x : State F s.shape n) (v : Fin x.count → F) (pos : 0 < n) :
    let out := play O a d u n h x v
    ∃ cnt : out.exit.count = s.shape.fresh 0,
      ∀ j, out.mix j = a.r.fresh ⟨0,pos.trans_le h⟩ (Fin.cast cnt j) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => exact ⟨rfl,fun _ => rfl⟩
    | succ n =>
      rw [play]
      exact ih (by omega) _ (a.r.fresh ⟨n+1,h⟩) (by omega)

theorem weightsAtExit (input : Binary.Sum F s.shape.m s.shape.depth)
    (d : Disclosure s) (pos : 0 < s.shape.depth) (x : StageDraw s) (v : LinkWeights s)
    (control : a.r = rounds (closing x) v) :
    let y := render O a input d u
    ∃ cnt : y.exit.count = s.shape.fresh 0, mix a y.exit y.mix = reindex s y.exit cnt v := by
  obtain ⟨cnt,weights⟩ := exitMix O a u d _ le_rfl
    (start input a.c.anchors d.2.1) Fin.elim0 pos
  refine ⟨cnt,?_⟩
  rw [control] at weights
  funext j
  rcases j with j|j|j
  · change a.r.anchors j = _
    rw [control]
    rfl
  · exact weights j
  · change a.r.links j = _
    rw [control]
    rfl


/-- Even when the previous result was obtained with a different choice
of future draws, its actual link equation is the one in the new plan. -/
theorem carried_eq {t : Schedule} (layout : Sender.Split s t.shape)
    (depth : s.shape.depth = 4)
    (code : ∀ y i, Boundary.encode y i.val = b.c.code.encode y i)
    (input : Binary.Sum F s.shape.m s.shape.depth)
    (left : Ready a input) (right : Ready b input)
    (pins : a.c.anchors = b.c.anchors) (rolls : a.roll = b.roll) (same : a.t w = b.t w)
    (x : StageDraw s) (v : LinkWeights s) (control : b.r = rounds (closing x) v) :
    let old := render O a input (disclose a.c a.t w) u
    let d := disclose b.c b.t w
    let new := render O b input d u
    ∃ cnt : old.exit.count = s.shape.fresh 0,
      carried (t := t) layout (old.result a w) b.c.sample (reindex s old.exit cnt v) =
        link O b d new (b := t.shape) layout := by
  intro old d new
  obtain ⟨cnt,weights⟩ := weightsAtExit O b u input d (by omega) x v control
  have result : old.result a w = new.result b w :=
    (stable O w a b u input left right pins rolls same).2
  have positions : values b d = Sender.values s (new.result b w) b.c.sample :=
    values_eq b w depth code
  change ∃ h : (old.result a w).exit.count = s.shape.fresh 0,
    carried (t := t) layout (old.result a w) b.c.sample
      (reindex s (old.result a w).exit h v) = _
  rw [result]
  refine ⟨cnt,?_⟩
  unfold link carried
  rw [positions,weights]
  rfl

end Review.Fields
