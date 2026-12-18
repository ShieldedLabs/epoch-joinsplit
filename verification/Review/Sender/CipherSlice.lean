import Review.Sender.SumSlice
import Review.Sender.SwitchSlice

/-! Fix the observed ciphertext. Either search program contributes
exactly when the original reduction on its winning tape encrypts to
that ciphertext. Keep the entire history as an argument of the score. -/
noncomputable section
namespace Review.InnerSender
open Fields Finset
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
attribute [local irreducible] seek rounds switches publicRounds publicSwitches scRun swRun scEnd InnerTape.clear InnerTape.plan skipMessage values startSum startSwitch

variable (I : Circuit) (bits : Bits) (p c : Pads)

private theorem present {P : Prop} [Decidable P] {a : ℝ} (h : (if P then a else 0) ≠ 0) : P :=
  by_contra fun e => h (ite_eq_right e)

private theorem firstPart {t : InnerTape} (eq : (t.clear I bits).unmask p = c) :
    skipMessage I bits t.high + p.skip = c.skip := by
  rw [parts] at eq
  exact congrArg Scalars.skip eq

private theorem sumPart {t : InnerTape} (eq : (t.clear I bits).unmask p = c) :
    combine 21 (sumMessages I bits t) p.rounds = c.rounds := by
  rw [parts] at eq
  exact congrArg Scalars.rounds eq

private theorem nextPart {t : InnerTape} {y : State 0} (last : terminal I bits t = y)
    (eq : (t.clear I bits).unmask p = c) :
    ((values I bits y).1 + p.a,(values I bits y).2 + p.b) = (c.a,c.b) := by
  rw [parts,last] at eq
  exact congrArg (fun r => (r.a,r.b)) eq

private theorem endPart {t : InnerTape} {y : State 0} (last : terminal I bits t = y)
    (eq : (t.clear I bits).unmask p = c) :
    combine 7 (swRun I bits t (Frobenius.pack gf128TraceBasis bits) 7 (entry I bits t y)).1
      p.frob = c.frob := by
  rw [parts,switchMessages,last] at eq
  exact congrArg Scalars.frob eq

private theorem finish (t : InnerTape) {m : Msg 21} {y : State 0} {s : Messages GF128 7}
    (sc : sumMessages I bits t = m) (last : terminal I bits t = y)
    (sw : (swRun I bits t (Frobenius.pack gf128TraceBasis bits) 7 (entry I bits t y)).1 = s) :
    t.clear I bits = ⟨skipMessage I bits t.high,m,(values I bits y).1,(values I bits y).2,s⟩ := by
  rw [parts,switchMessages,sc,last,sw]

theorem slice (pay : History → InnerProof × Plan → ℝ) :
    released (send I bits p) (fun l v => if v.1.cipher = c then pay l v else 0) =
    released (simulate I c) (fun l v => if (v.2.clear I bits).unmask p = c then
      pay l (v.1,v.2.plan I c) else 0) := by
  simp only [send,simulate,released_bind,released_pure]
  apply releaseEq
  rintro l ⟨i,h⟩
  let s := skipMessage I bits h
  let start := {zeroPads with skip := s}
  by_cases good : s + p.skip = c.skip
  case neg =>
    trans (0 : ℝ)
    · iterate 4 (apply releaseZero; intros _ _)
      by_contra hit
      have cond := present hit
      have eq := congrArg Scalars.skip cond
      dsimp only [Scalars.unmask] at eq
      exact good eq
    · symm
      iterate 4 (apply releaseZero; intros _ _)
      by_contra hit
      have cond := present hit
      have eq := firstPart I bits p c cond
      dsimp only at eq
      exact good eq
  have sk : skip h c = skip h (start.unmask p) := by
    unfold skip Scalars.unmask
    simp only [start,← good]
  rw [sk]
  apply releaseEq
  rintro k ⟨j,z⟩
  have skState : (fun w => startSum h z (c.unmask w)) =
      fun w => startSum h z ((start.unmask p).unmask w) := by
    funext w
    simp only [startSum,Scalars.unmask,start,← good]

  simp only [skState]
  apply sumSlice
  · intro l r hit
    obtain ⟨_,_,hit⟩ := releaseHit hit
    obtain ⟨_,_,hit⟩ := releaseHit hit
    exact congrArg Scalars.rounds (present hit)
  · intro l r hit
    obtain ⟨_,_,hit⟩ := releaseHit hit
    obtain ⟨_,_,hit⟩ := releaseHit hit
    have eq := sumPart I bits p c (present hit)
    dsimp only [sumMessages,initial] at eq
    rw [decrypt]
    exact ⟨_,fun _ _ => rfl,eq⟩
  intro l' sc same correct
  let ab := values I bits (sc.last p)
  let mid := {start with rounds := sc.clear, a := ab.1, b := ab.2}
  have scEq (t : InnerTape) (hi : t.high = h) (hz : t.skip = z) (hs : t.step = sc.coins) :
      sumMessages I bits t = sc.clear ∧ terminal I bits t = sc.last p := by
    have ok := correct t (fun i _ => congrFun hs i)
    rw [decrypt] at ok
    unfold terminal sumMessages initial
    rw [hi,hz,ok.1]
    exact ⟨rfl,ok.2⟩
  by_cases agree : (ab.1 + p.a,ab.2 + p.b) = (c.a,c.b)
  case neg =>
    trans (0 : ℝ)
    · iterate 2 (apply releaseZero; intros _ _)
      by_contra hit
      have eq := congrArg (fun v : Pads => (v.a,v.b)) (present hit)
      dsimp only [Scalars.unmask] at eq
      exact agree eq
    · symm
      iterate 2 (apply releaseZero; intros _ _)
      by_contra hit
      have cond := present hit
      exact agree (nextPart I bits p c (scEq _ rfl rfl rfl).2 cond)
  obtain ⟨ea,eb⟩ := Prod.mk.inj agree
  have mixEq : mix sc.trace.last c = mix sc.last (mid.unmask p) := by
    simp only [InnerCheck.mix,Rounds.trace,Scalars.unmask,mid,← ea,← eb]
  rw [mixEq]
  apply releaseEq
  rintro l'' ⟨k',u⟩
  have stateEq : (fun w => startSwitch I (sc.trace.last w) (c.unmask w) u) =
      fun w => startSwitch I (sc.last w) ((mid.unmask p).unmask w) u := by
    funext w
    simp only [startSwitch,Rounds.trace,Scalars.unmask,mid,← ea,← eb]
  simp only [stateEq]
  apply switchSlice I bits
  · intro l r hit
    exact congrArg Scalars.frob (present hit)
  · intro l r hit
    have cond := present hit
    have eq := endPart I bits p c (scEq _ rfl rfl rfl).2 cond
    rw [decrypt]
    simp only [entry,startSwitch] at eq ⊢
    exact ⟨_,fun _ _ => rfl,eq⟩
  intro l''' sw frobEq swOk
  rw [decrypt] at swOk
  have cipher : ({mid with frob := sw.clear} : Pads).unmask p = c := by
    simp only [Scalars.unmask,mid,start,good,same,ea,eb,frobEq]
  let m : InnerProof := ⟨c,labels i j sc.ids k' sw.ids⟩
  let t : InnerTape := ⟨h,z,sc.coins,u,sw.coins,m.label 30⟩
  obtain ⟨a,b⟩ := scEq t rfl rfl rfl
  have dec : (t.clear I bits).unmask p = c := by
    have swEq := swOk t (fun _ _ => rfl)
    simp only [startSwitch] at swEq
    rw [finish I bits t a b (s := sw.clear) (by simpa only [entry,startSwitch] using swEq)]
    exact cipher
  erw [ite_eq_left cipher,ite_eq_left dec,cipher]
  rfl

end Review.InnerSender
