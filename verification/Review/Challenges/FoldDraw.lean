import Review.Challenges.SearchDraw

/-! Draw the field challenges for a whole stage first. The work searches
still have their original failure probabilities. The observer receives
all the answers for the successful path in their original order. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Inner Binary Folding
open Privacy.RS Privacy.RS.Concrete Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {s : Schedule} {n : ℕ}

abbrev Payload (s : Schedule) (n : ℕ) := F × Weights F n (s.shape.fresh n)
abbrev Roll (s : Schedule) (n : ℕ) := Points F s.shape n × Payload s n
abbrev Rolls (s : Schedule) (n : ℕ) := ∀ i : Fin n, Roll s i.val
abbrev Job (s : Schedule) (n : ℕ) :=
  SearchTape (Nonce s.shape) (2^s.shape.workBits) (Payload s n)
abbrev Jobs (s : Schedule) (n : ℕ) := ∀ i : Fin n, Job s i.val

local instance {k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

def Stage.roll (a : Stage s) (i : Fin s.shape.depth) : Roll s i.val :=
  (a.c.fresh i,a.c.r i,pack (a.r.fresh i) i.val)

def extend {T : ℕ → Type} (z : T n) (rest : ∀ i : Fin n, T i.val) :
    ∀ i : Fin (n+1), T i.val :=
  Fin.snoc (α := fun i => T i.val) rest z

theorem splitRolls (pay : Rolls s (n+1) → ℝ) :
    (𝔼 z, pay z) = 𝔼 p, 𝔼 y, 𝔼 r, pay (extend (T := Roll s) (p,y) r) := by
  let e := Fin.snocEquiv (fun i : Fin (n+1) => Roll s i.val)
  refine (Fintype.expect_equiv e (fun v => pay (e v)) pay (fun _ => rfl)).symm.trans ?_
  rw [← univ_product_univ,expect_product,← univ_product_univ,expect_product]
  rfl

variable (ids : List (Nonce s.shape))

def work : (n : ℕ) → (Jobs s n → ℝ) → ℝ
  | 0, pay => pay (fun i => i.elim0)
  | n+1, pay => SearchTape.draw ids
    (fun j => work n (fun u => pay (extend (T := Job s) j u))) (fun _ => 0)

theorem work_congr (f g : Jobs s n → ℝ)
    (eq : ∀ u, (∀ i, (u i).Valid ids) → f u = g u) : work ids n f = work ids n g := by
  induction n with
  | zero => exact eq _ (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [work,work]
    apply SearchTape.congr
    intro j hit
    apply ih
    intro u ok
    apply eq
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [extend,Fin.snoc_last] using hit
    | cast i => simpa only [extend,Fin.snoc_castSucc] using ok i

variable {D : Type} (O : D → Type) [∀ d, Fintype (O d)]
  (w : Composition.Word)

def score (a : Stage s) (u : Attempts s) (h : n ≤ s.shape.depth)
    (x : State F s.shape n) (v : Fin x.count → F)
    (pay : Log (Outer.Answer F s.shape O) → Sender.Result s.shape n → ℝ) :=
  let out := play O a (disclose a.c a.t w) u n h x v
  pay out.log ⟨out.message,out.exit,Query.Running.out a.c a.t w⟩

/-- A plan may use later draws, even those in other stages. We only
require the remaining probes and closing answers to be the selected
coordinates, and the current state and table to agree for every draw. -/
theorem remaining (h : n ≤ s.shape.depth)
    (x : State F s.shape n) (table : Table F s.shape.m n)
    (plan : Rolls s n → Stage s) (jobs : Jobs s n → Attempts s)
    (v : Rolls s n → Fin x.count → F)
    (rolls : ∀ z i, (plan z).roll (Fin.castLE h i) = z i)
    (subjobs : ∀ u i, jobs u (Fin.castLE h i) = u i)
    (ok : ∀ z, Aligned (plan z) h x (v z))
    (same : ∀ z, atDepth (plan z).t (plan z).c.r n h w = table)
    (pay : Log (Outer.Answer F s.shape O) → Sender.Result s.shape n → ℝ) :
    released (Sender.rounds O ids n x table) pay =
      𝔼 z, work ids n (fun u => score O w (plan z) (jobs u) h x (v z) pay) := by
  induction n with
  | zero =>
    rw [Sender.rounds,released_pure,← Fintype.expect_const (ι := Rolls s 0) (pay _ _)]
    apply expect_congr rfl
    intro z _
    simp only [work,score,play,Query.Running.out,same]
  | succ n ih =>
    rw [Sender.rounds,released_bind,released_ask,splitRolls]
    apply expect_congr rfl
    intro p _
    let g := Wire.header x table
    let e := answer p table
    simp only [released_bind,Sender.work,work]
    erw [SearchTape.success (m := 2^s.shape.workBits) (A := Payload s n)]
    apply expect_congr rfl
    intro y _
    rw [← SearchTape.average]
    apply SearchTape.congr
    intro j _
    let i : Fin s.shape.depth := ⟨n,h⟩
    let next := advance x g.packet p e (0,y)
    let past := fun r : Rolls s n => extend (T := Roll s) (p,y) r
    let future := fun u : Jobs s n => extend (T := Job s) j u
    let a := fun r => plan (past r)
    have head (r) : (a r).roll i = (p,y) := by
      have eq := rolls (past r) (Fin.last n)
      rw [show past r (Fin.last n) = (p,y) from Fin.snoc_last ..] at eq
      exact eq
    have found (u) : jobs (future u) i = j := by
      exact (subjobs (future u) (Fin.last n)).trans (Fin.snoc_last ..)
    have fields (r) : (a r).c.fresh i = p ∧ (a r).c.r i = y.1 ∧
        pack ((a r).r.fresh i) n = y.2 := by
      obtain ⟨hp,hy⟩ := Prod.mk.inj (head r)
      exact ⟨hp,congrArg Prod.fst hy,congrArg Prod.snd hy⟩
    have aligned (r) : Aligned (a r) i.isLt.le next ((a r).r.fresh i) := by
      have step := (ok (past r)).advance g.packet e
      obtain ⟨hp,hr,hw⟩ := fields r
      dsimp only at step
      simp only [a,i] at hp hr hw
      erw [hp,hr,hw] at step
      exact step
    have folded (r) : atDepth (a r).t (a r).c.r n i.isLt.le w = fold y.1 table := by
      rw [(a r).down i,(fields r).2.1,same (past r)]
    have smaller (r) (k : Fin n) : (a r).roll (Fin.castLE i.isLt.le k) = r k :=
      (rolls (past r) k.castSucc).trans (Fin.snoc_castSucc ..)
    have before (u) (k : Fin n) : jobs (future u) (Fin.castLE i.isLt.le k) = u k :=
      (subjobs (future u) k.castSucc).trans (Fin.snoc_castSucc ..)
    rw [ih i.isLt.le next (fold y.1 table) a (jobs ∘ future)
      (fun r => (a r).r.fresh i) smaller before aligned folded]
    apply expect_congr rfl
    intro r _
    congr 1
    funext u
    have headerEq : header ((disclose (a r).c (a r).t w).2.2 i) = g :=
      ((ok (past r)).header w).symm.trans (congrArg (Wire.header x) (same _))
    have replyEq : ((disclose (a r).c (a r).t w).2.2 i).2.2 = e := by
      change answer ((a r).c.fresh i) (atDepth (a r).t (a r).c.r (n+1) h w) = e
      rw [(fields r).1,same (past r)]
    obtain ⟨hp,hr,hw⟩ := fields r
    simp only [score,play,released_pure,List.append_nil,Function.comp_apply]
    simp only [a,i,past,future] at headerEq replyEq hp hr hw found ⊢
    erw [headerEq,replyEq,hp,hr,hw,found]
    rfl


/-- On a complete stage the initial state is public. The plan has to
supply the same entry pins and mixed claim for every set of fresh rolls. -/
theorem stage (table : Sender.TableAt s) (input : Binary.Sum F s.shape.m s.shape.depth)
    (pins : Pins F s.shape) (plan : Rolls s s.shape.depth → Stage s)
    (rolls : ∀ z, (plan z).roll = z) (ready : ∀ z, Ready (plan z) input)
    (anchors : ∀ z, (plan z).c.anchors = pins) (same : ∀ z, (plan z).t w = table)
    (pay : Log (Outer.Answer F s.shape O) → Sender.Stage s → ℝ) :
    released (Sender.rounds O ids s.shape.depth
      (start input pins (fun j => eval (pins j) table)) table) pay =
    𝔼 z, work ids s.shape.depth fun u =>
      let a := plan z
      let out := render O a input (disclose a.c a.t w) u
      pay out.log (out.result a w) := by
  let x := start (s := s.shape) input pins (fun j => eval (pins j) table)
  have ok (z) : Aligned (plan z) le_rfl x Fin.elim0 := by
    have h := beginStage (plan z) input (ready z).1 (ready z).2 (fun j => eval (pins j) table)
    rw [anchors] at h
    exact h
  rw [remaining ids O w le_rfl x table plan id (fun _ => Fin.elim0)
    (fun z i => congrFun (rolls z) i) (fun _ _ => rfl) ok
    (fun z => by rw [Stage.top,same])]
  apply expect_congr rfl
  intro z _
  congr 1
  funext u
  have pin : (disclose (plan z).c (plan z).t w).2.1 = fun j => eval (pins j) table := by
    rw [← anchors z,← same z]
    rfl
  dsimp only [render]
  rw [pin,anchors]
  rfl

end Review.Fields
