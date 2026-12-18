import RankFree.Send

/-! Replay the actual two encoders. The projection, carry and link
arguments work for every RS code. Only the verifier needs regularity. -/
noncomputable section
namespace Review.LinkShear.Honest
open DriftLab Binary Folding Ironwood Boundary Online Outer Inner Check
open OuterProof (Tree FirstTree Trials Statement Proof FirstResult commit)
open Sender (TableAt Stage Split Next Faithful Sample)
open Commitment.Projection
open FiatShamir.Blake3 (Digest)
open scoped Classical
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1200000

variable {s : Schedule} {b : Shape} (code : RS.Code s F)

theorem projected (u : TableAt s) (path : Path F s.shape.depth 0) (i : s.Position) :
    path.apply (encoded code u i) Fin.elim0 = code.encode (path.apply u Fin.elim0) i := by
  let view := s.view code.encode (fun i => some (encoded code u i))
  have initial : i ∈ view.support .start u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hit := (Finset.mem_filter.mp (view.support_path path u initial)).2
  exact congrFun (Option.some.inj hit) Fin.elim0

variable (layout : Split s b) (u : TableAt s) (tree : Tree s.logN) (r : Stage s)

theorem carryTrue (valid : Faithful s u r) (pos : Sample s) (w : Link.Index r.exit s.queries → F) :
    (carry (s := s) (b := b) code.encode layout.symm r.exit pos
      (fun j => code.encode (r.column Fin.elim0) (pos j)) w).holds (layout r.column) := by
  rw [carry_eq]
  apply Batch.honest
  obtain ⟨⟨_,ordinary,anchors,fresh⟩,linear,_⟩ := valid
  unfold Wire.linear at linear
  simp only [Binary.Sum.holds,Binary.Sum.value,linear,Pi.zero_apply,zero_mul,zero_add] at ordinary
  constructor
  · change Equation.dot _ (layout.symm (layout r.column)) = _
    rw [layout.symm_apply_apply]
    exact ordinary
  rintro (i|i|i)
  · change Equation.dot _ (layout.symm (layout r.column)) = _
    rw [layout.symm_apply_apply]
    exact anchors i
  · change Equation.dot _ (layout.symm (layout r.column)) = _
    rw [layout.symm_apply_apply]
    exact fresh i
  · change code.encode (layout.symm (layout r.column) Fin.elim0) (pos i) = _
    rw [layout.symm_apply_apply]
    rfl

variable (ids : List Link.Trial) (nonces : List (Nonce b))
theorem nextCorrect
    (port : ∀ {A : Type}, Check (transition s b) A → Check Online.Oracle A)
    (h : Online.Log) (l : DriftLab.Log (transition s b))
    (read : ∀ {A} (p : Check (transition s b) A) y, Pass h (port p) y ↔ Pass l p y)
    (bits : ℕ) (coeff : coefficient r.exit.path ≠ 0)
    {n : ℕ} (id : BitVec 16) (width : 2^s.shape.depth = n*4)
    (a : Stamp) (root : a.root = tree.digest)
    (built : (commit id width (encoded code u)).replay h = some tree)
    (valid : Faithful s u r) (z : Next s b)
    (sent : Pass h (port (next code bits layout u tree r ids nonces)) z) :
    (∃ y, Pass h (Boundary.link port layout.symm id width a r.exit z.message z.old code.encode) y ∧
      Pass h (port (folds y z.message.2)) z.result.exit) ∧
    (z.result.exit.exact z.result.column ∧ Wire.linear z.result.exit ∧
      z.result.exit.path.apply (layout r.column) = z.result.column) ∧ coefficient z.result.exit.path ≠ 0 := by
  rw [read] at sent
  simp only [next,pass_bind,pass_ask,pass_require,pass_pure] at sent
  obtain ⟨p,entry,_,_,⟨i,pos,tape⟩,sample,⟨j,w⟩,mix,out,round,rfl⟩ := sent
  let t := layout r.column
  let y := fun k => eval (p k) t
  let pin : Link.Context GF128 s.shape b := (r.exit,⟨p,y⟩)
  let opened : Link.Opened GF128 s.Position s.shape b s.queries := ⟨pin,i.1,0,pos⟩
  have draw : l.lookup (.outside (.positions pin i)) = some (0,pos,tape) :=
    Search.winner (O := transition s b) (fun k => .outside (.positions pin k))
      (m := 2^queryBits) (fun _ => Equiv.refl (Link.Reservation s.Position s.queries))
      _ _ _ _ sample
  have coins : l.lookup (.outside (.weights opened j)) = some (0,w) :=
    Search.winner (O := transition s b) (fun k => .outside (.weights opened k))
      (m := 2^13) (fun _ => Equiv.refl (Link.Mix opened)) _ _ _ _ mix
  let c := carry (s := s) (b := b) code.encode layout.symm r.exit pos (fun j => code.encode (r.column Fin.elim0) (pos j)) w
  let start := Folding.start (s := b) c p y
  have initial : start.exact t :=
    ⟨trivial,carryTrue code layout u r valid pos w,fun _ => rfl,fun k => Fin.elim0 k⟩
  obtain ⟨sentRounds,nz⟩ := forget _ bits nonces l start t _ out one_ne_zero round
  obtain ⟨played,final⟩ := Sender.correct _ nonces l t start t out rfl initial rfl sentRounds
  refine ⟨⟨start,?_,?_⟩,final,nz⟩
  · have auth := (OuterProof.authentic id width (encoded code u) tree pos h built r.exit.path).mpr coeff
    simp only [projected,valid.2.2] at auth
    simp only [Boundary.link,Next.message,pass_bind,read,pass_ask,pass_require,pass_pure,root]
    refine ⟨p,entry,(0,pos,tape),draw,(),⟨valid.1.1,valid.2.1,rfl⟩,True,?_,(),trivial,
      (0,w),coins,(),rfl,rfl⟩
    rw [pass_key,pass_use]
    rw [scope_replay] at auth
    exact auth
  · rw [read,Boundary.folds,pass_use]
    exact played

variable (trials : Trials) (w : Composition.Word) (claim : Stamp → EntryPin → Boundary.Claim)

theorem firstCorrect (a : Stamp) (h : Online.Log) (pin : EntryPin) (r : Stage First.schedule)
    (sent : Pass h (atKey (.first a) (initial trials.first w claim a)) (pin,r))
    (valid : (claim a pin).holds w) (lin : (claim a pin).quadratic = 0) :
    Pass h (atKey (.first a) (ask (O := Online.Reply (.first a)) .entry)) pin.points ∧
    Pass h (atKey (.first a) (folds (O := Routes.Closed)
      (Folding.start (s := First.shape) (claim a pin) pin.points pin.values) r.message)) r.exit ∧
    Faithful First.schedule w r ∧ coefficient r.exit.path ≠ 0 := by
  simp only [pass_key,initial,pass_bind,pass_require,pass_pure,Prod.mk.injEq] at sent
  obtain ⟨p,hit,_,_,z,round,rfl,rfl⟩ := sent
  let x := Folding.start (s := First.shape) (claim a ⟨p,fun i => eval (p i) w⟩) p
    (fun i => eval (p i) w)
  obtain ⟨played,nz⟩ := forget Routes.Closed 9 trials.first _ x w [] z one_ne_zero round
  obtain ⟨seen,rest⟩ := Sender.correct _ _ _ w x w z rfl
    ⟨trivial,valid,fun _ => rfl,fun i => Fin.elim0 i⟩ lin played
  refine ⟨(pass_key ..).mpr hit,?_,rest,nz⟩
  rw [pass_key,Boundary.folds,pass_use]
  exact seen

private theorem terminal_eq (u : TableAt Third.schedule) (t : Tree Third.schedule.logN)
    (z : Stage Third.schedule) (ids : List Link.Trial)
    (reg : Terminal.regular z.exit) (nz : coefficient z.exit.path ≠ 0) :
    Sender.terminal u t z ids = terminal u t z ids := by
  simp only [Sender.terminal,require,ite_eq_left (And.intro reg nz)]
  rfl

/-- A real release for a true linear claim can fail verification only
when the terminal equations are singular. No distributional hypotheses. -/
theorem replay (x : Security.Public) (d : Digest) (h : Online.Log) (s : Statement)
    (p : Proof) (e : Terminal.Exit F)
    (sent : Pass h (attempt trials w claim x d) ((s,p),e))
    (valid : s.claim.holds w) (lin : s.claim.quadratic = 0) (reg : Terminal.regular e) :
    ∃ out, Pass h (verifier basis s p) out := by
  simp only [attempt,send,pass_bind,pass_use,pass_pure,Prod.mk.injEq] at sent
  obtain ⟨tree,built,r,firstHit,⟨_,_⟩,sent,⟨rfl,rfl⟩,rfl⟩ := sent
  let a := Reference.stamp x ⟨d,tree.digest⟩
  obtain ⟨entryHit,fold₁,firstOK,nz₁⟩ := firstCorrect trials w claim a h r.1 r.2 firstHit valid lin
  simp only [later,pass_bind,pass_use,pass_pure,Prod.mk.injEq] at sent
  obtain ⟨middle,midBuilt,y,second,last,lastBuilt,z,third,lastMsg,finish,rfl,rfl⟩ := sent
  let b := { a with root := middle.digest }
  let c := { a with root := last.digest }
  let codes := setup (basis a)
  obtain ⟨⟨u,link₁,fold₂⟩,secondOK,nz₂⟩ := nextCorrect codes.first (b := Second.shape)
    (Link.splitColumn F 4 12) w tree r.2 trials.link trials.second
    (atKey (.second a b)) h _ (fun v => pass_key h (.second a b) v)
    5 nz₁ (n := 4) 0 rfl a rfl built firstOK y second
  obtain ⟨⟨v,link₂,fold₃⟩,thirdOK,nz₃⟩ := nextCorrect codes.second (b := Third.shape)
    (Link.splitColumn F 5 7) _ middle y.result trials.link trials.third
    (atKey (.third a b c)) h _ (fun q => pass_key h (.third a b c) q)
    2 nz₂ (n := 4) 1 rfl b rfl midBuilt secondOK z third
  erw [← terminal_eq (Link.splitColumn F 5 7 y.result.column) last z.result trials.link reg nz₃] at finish
  have done := Sender.terminalCorrect _ last z.result trials.link a b c h rfl lastBuilt thirdOK
    lastMsg finish
  simp only [verifier,OuterProof.verifyWith,primary_eq,secondary_eq,verifyStages,pass_bind,pass_pure]
  exact ⟨_,r.1.points,entryHit,r.2.exit,fold₁,u,link₁,y.result.exit,fold₂,
    v,link₂,z.result.exit,fold₃,z.result.column,done,rfl⟩

end Review.LinkShear.Honest
