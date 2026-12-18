import Review.Challenges.ChallengePlan

/-! The first four folds include the entry draw and the choice of
equation after the public entry evaluations. Hold every later challenge
fixed. The continuation can read the entire prior and current log. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding
open Privacy.RS Privacy.RS.Concrete Privacy.RS.Query Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable (k : Controls) (m : Masks) (α : F) (w : Composition.Word)

def mixed (c : Concrete.Claim) : Boundary.Claim :=
  ⟨0,Running.vector c.lhs + α • scatter m,c.rhs + α * Equation.dot (scatter m) w⟩

theorem initial_eq (c : Concrete.Claim) (x : Three) :
    let o := k.sender (winners x)
    let z := points m α x
    initial o c z ((o.plan c z).view w).1 = mixed m α w c := by
  intro o z
  have hw : Draws.weights z = m := PointDraw.weights _ _ _
  have ha : Draws.alpha z = α := PointDraw.alpha _ _ _
  have coeff : (o.plan c z).first.coeff ⟨3,by decide⟩ =
      Running.vector c.lhs + Draws.alpha z • scatter (Draws.weights z) :=
    (firstReady o c z 0).2
  change initial o c z (Equation.dot (scatter (Draws.weights z)) w) = _
  rw [initial,coeff,hw,ha]
  rfl

def pin (p : Pins F First.shape) : Online.EntryPin := ⟨p,fun j => eval (p j) w⟩

/-- Recovery records two local histories between entry and the first
fold. The standalone sender has no calls in either context. -/
structure EntryLogs where
  inner : Log Composition.Draw
  bridge : Log Composition.Answer

def EntryLogs.empty : EntryLogs := ⟨[],[]⟩

def EntryLogs.calls (logs : EntryLogs) (a : Online.Stamp) (e : Online.EntryPin) :=
  liftLog (.inner a e) logs.inner ++ liftLog (.bridge a e) logs.bridge

def EntryLogs.record (logs : EntryLogs) (a : Online.Stamp) (e : Online.EntryPin)
    (folds : Log (Online.Reply (.first a))) : Online.Log :=
  ⟨⟨.first a,.entry⟩,e.points⟩ :: (logs.calls a e ++ liftLog (.first a) folds)

def firstScore (w : Composition.Word) (a : Online.Stamp) (ids : List (Nonce S₁.shape))
    (h : Online.Log) (logs : EntryLogs) (claim : Online.Stamp → Online.EntryPin → Boundary.Claim)
    (pay : Online.Log → OuterProof.FirstResult → ℝ) :=
  𝔼 p : Pins F First.shape,
    let e := pin w p
    let base := start (s := First.shape) (claim a e) p e.values
    released (Sender.rounds Routes.Closed ids First.shape.depth base w) fun l r =>
      pay (h ++ logs.record a e l) (e,r)

theorem standalone (a : Online.Stamp) (ids : List (Nonce S₁.shape)) (h : Online.Log)
    (claim : Online.Stamp → Online.EntryPin → Boundary.Claim)
    (pay : Online.Log → OuterProof.FirstResult → ℝ) :
    OuterProof.independent (OuterProof.first ids w claim a) h (fun l y => y.elim 0 (pay l)) =
      firstScore w a ids h .empty claim pay := by
  rw [OuterProof.first,structured _ (by simp [OuterProof.branch]),OuterProof.localFirst,logged,firstScore]
  apply expect_congr rfl
  intro p _
  let base := start (s := First.shape) (claim a (pin w p)) p (pin w p).values
  let next := fun (l : Log (Online.Reply (.first a))) y =>
    pay (h ++ liftLog (.first a) (⟨.entry,p⟩ :: l)) y
  change released (Sender.rounds Routes.Closed ids First.shape.depth base w >>=
    fun r => pure (pin w p,r)) next = _
  rw [released_bind]
  simp only [released_pure,List.append_nil]
  rfl

theorem firstDraws (b : StageDraw S₂) (d : StageDraw S₃)
    (a : Online.Stamp) (ids : List (Nonce S₁.shape)) (h : Online.Log) (logs : EntryLogs)
    (claim : Online.Stamp → Online.EntryPin → Boundary.Claim)
    (bridge : Online.EntryPin → Concrete.Claim)
    (eq : ∀ p, claim a (pin w p) = mixed m α w (bridge (pin w p)))
    (pay : Online.Log → OuterProof.FirstResult → ℝ) :
    firstScore w a ids h logs claim pay =
      𝔼 x : StageDraw S₁, work (s := S₁) ids S₁.shape.depth fun u =>
        let o := k.sender (winners (x,b,d))
        let z := points m α (x,b,d)
        let c := bridge (pin w x.1)
        let v := (o.plan c z).view w
        let out := render Routes.Closed (first o c z) (initial o c z v.1) v.2.1 u
        pay (h ++ logs.record a (pin w x.1) out.log)
          (pin w x.1,out.result (first o c z) w) := by
  rw [firstScore]
  conv_rhs => rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro p _
  let c := bridge (pin w p)
  let plan := fun r : Rolls S₁ S₁.shape.depth =>
    first (k.sender (winners ((p,r),b,d))) c (points m α ((p,r),b,d))
  have ready (r) : Ready (plan r) (claim a (pin w p)) := by
    rw [eq,← initial_eq k m α w _ ((p,r),b,d)]
    exact firstReady _ _ _ _
  have fit (r) : Matches (p,r) (plan r) := (schedule k c m α ((p,r),b,d)).1
  dsimp only
  erw [stage (s := S₁) ids Routes.Closed w w (claim a (pin w p)) p plan
    (fun r => (fit r).2) ready (fun r => (fit r).1) (fun _ => rfl)]
  apply expect_congr rfl
  intro r _
  rw [eq,← initial_eq k m α w _ ((p,r),b,d)]
  rfl

end Review.Fields
