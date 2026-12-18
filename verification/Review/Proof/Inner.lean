import Review.Inner

noncomputable section
namespace Review
open Ironwood Ironwood.Inner Ironwood.Composition Boundary InnerCheck Drift
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

/-- Project the four matrices of an arbitrary inner-verifier instance. -/
def matrices (I : Circuit) : Key := ⟨I.a, I.b, I.c, I.copy⟩

variable {A B C : Type}
private theorem next {p : Check Draw A} {k f : A → Check Draw B}
    (h : ∀ a, k a = f a) : (p >>= k) = (p >>= f) := by rw [funext h]

private theorem assoc (p : Check Draw A) (k : A → Check Draw B) (f : B → Check Draw C) :
    ((p >>= k) >>= f) = (p >>= fun a => k a >>= f) := by
  change Check.bind (Check.bind p k) f = Check.bind p (fun a => Check.bind (k a) f)
  simp only [Check.bind,Algo.bind_assoc]
  congr 2
  funext a
  cases a <;> rfl

private theorem round_start {n : ℕ} {x y : Pads → State n} (e : x = y)
    (label : Fin n → Label) (m : Pads → Msg n)
    (hx : ∀ w, (x w).y = (x zeroPads).y) (hy : ∀ w, (y w).y = (y zeroPads).y) :
    rounds n label x m hx = rounds n label y m hy := by subst y; rfl

private theorem rounds_eq (I : Circuit) (n : ℕ) (label : Fin n → Label)
    (x : Pads → State n) (m : Pads → Msg n) (h : ∀ w, (x w).y = (x zeroPads).y)
    (k : ((Pads → State 0) × Msg n) → Check Draw A)
    (f : ((Pads → State 0) × (ℕ → Choice)) → Check Draw A)
    (agree : ∀ last cs r, (∀ t : InnerTape, (∀ i < n, t.step i = r i) →
      (∀ w, last w = t.last I n (x w) (m w)) ∧
      cs = t.sc n (x zeroPads) (m zeroPads)) → k (last,cs) = f (last,r)) :
    (rounds n label x m h >>= k) = (sumcheck n label x m h >>= f) := by
  induction n generalizing f with
  | zero => exact agree x () _ (fun _ _ => ⟨fun _ => rfl,rfl⟩)
  | succ n ih =>
    rw [rounds,sumcheck]
    conv_lhs => erw [assoc]
    conv_rhs => rw [assoc]
    apply next
    intro a
    rw [assoc,assoc]
    have advance_eq : (fun w => Sumcheck.advance (x w,(m w).1)
        ⟨a.val,by rw [h w]; exact a.property⟩) = advance x m (extend a) := by
      funext w
      unfold advance
      apply congrArg
      apply Subtype.ext
      change a.val = (extend a ((x w).y 0)).val
      rw [h w]
      simp [extend]
    erw [round_start advance_eq (Fin.tail label) (fun w => (m w).2) (fun w => congrArg Fin.tail (h w)) (fun w => congrArg Fin.tail (h w))]
    apply ih
    intro last cs r rest
    apply agree
    intro t ht
    have same : t.step n = extend a := by simpa using ht n (by omega)
    have earlier (i : ℕ) (hi : i < n) : t.step i = r i := by
      simpa only [ite_eq_right (Nat.ne_of_lt hi)] using ht i (by omega)
    have e := rest t earlier
    let u := x zeroPads
    let v := (m zeroPads).1
    let y := Sumcheck.advance (u,v) (t.step n (u.y 0))
    change (∀ w, last w = t.last I n (Sumcheck.advance (x w,(m w).1)
        (t.step n ((x w).y 0))) (m w).2) ∧
      (((u.y 0,a.val),cs) : Msg (n+1)) =
        ((u.y 0,(t.step n (u.y 0)).val),t.sc n y (m zeroPads).2)
    have eq : y = advance x m (extend a) zeroPads := by unfold y; rw [same]; rfl
    constructor
    · intro w
      rw [same]
      exact e.1 w
    · rw [eq,same,e.2]
      simp [extend,u]

private def finish (t : InnerTape) (I : Circuit) (n : ℕ) (x : FState n) (m : Messages F n) :=
  run t.oracle ((Frobenius.rounds gf128TraceBasis InnerTape.fixed (Ironwood.BinaryR1CS.publicHolds I)
    InnerTape.switchOracle n).reduce x m)

private theorem switches_eq (I : Circuit) (n : ℕ) (label : Fin n → Label)
    (x : Pads → FState n) (m : Pads → Messages F n)
    (k : ((Pads → FState 0) × Messages F n) → Check Draw A) (f : (ℕ → F) → Check Draw A)
    (agree : ∀ last rs a, (∀ t : InnerTape, (∀ i < n, t.frob i = a i) →
        rs = t.rho n ∧ ∀ w, last w = finish t I n (x w) (m w)) → k (last,rs) = f a) :
    (switches n label x m >>= k) = (switch n label x m >>= f) := by
  induction n generalizing f with
  | zero => exact agree x () _ (fun _ _ => ⟨rfl,fun _ => rfl⟩)
  | succ n ih =>
    rw [switches,switch]
    conv_lhs => erw [assoc]
    conv_rhs => rw [assoc]
    apply next
    intro r
    rw [assoc,assoc]
    apply ih
    intro last rs a rest
    apply agree
    intro t ht
    have now : t.frob n = r := by simpa using ht n (by omega)
    have e := rest t fun i hi => by
      simpa only [ite_eq_right (Nat.ne_of_lt hi)] using ht i (by omega)
    constructor
    · rw [InnerTape.rho,now,e.1]
    · intro w
      rw [← now] at e
      exact e.2 w

private theorem terminal (t : InnerTape) (I : Circuit) (m : Pads) :
    Frobenius.result (finish t I 7 (startSwitch I (t.terminal I m) m t.mix) m.frob) =
      ⟨(),(t.plan I m).coeff,score gf128Grid (t.plan I m).coins m⟩ := by
  have e := t.reduce I InnerTape.fixed m
  simp only [Ironwood.Inner.inner,Ironwood.Inner.protocol,Scalars.wire,Reduction.compose,
    run_bind,Frobenius.protocol,Reduction.repack,run] at e
  exact e

def computed (p : Plan) : Result :=
  ⟨p,fun w => score gf128Grid p.coins (p.cipher.unmask w),lambda p.coins⟩

private theorem bit_eq {n : ℕ} (j : Fin n) (l : List (Fin n)) :
    (if l.count j % 2 = 1 then (1 : F) else 0) = Drift.Binary.bit (Ironwood.BinaryR1CS.parity (Ironwood.BinaryR1CS.unitBit j) l) := by
  have h : Ironwood.BinaryR1CS.parity (Ironwood.BinaryR1CS.unitBit j) l = decide (l.count j % 2 = 1) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [Ironwood.BinaryR1CS.parity,Ironwood.BinaryR1CS.unitBit] at *
      by_cases e : a = j
      · subst a
        simp [ih]
        apply Bool.eq_iff_iff.mpr
        simp
        omega
      · simp [ih,e]
  simp [h,Drift.Binary.bit]

theorem transpose_eq (I : Circuit) (x : State 0) (m : Pads) (r : Ironwood.BinaryR1CS.Mix F) :
    transpose (matrices I) x r = (Ironwood.BinaryR1CS.transpose I skipNodes x (m.a,m.b) r).coeff := by
  unfold transpose
  simp only [bit_eq]
  rfl

theorem start_eq (I : Circuit) (x : State 0) (m : Pads) (r : Ironwood.BinaryR1CS.Mix F) :
    start (matrices I) x m r = startSwitch I x m r := by
  unfold start
  rw [transpose_eq I x m]
  rfl

theorem inner_eq (I : Circuit) (m : InnerProof) :
    inner (matrices I) m = (verifyInner I m >>= fun p => pure (computed p)) := by
  unfold inner verifyInner
  simp only [start_eq]
  rw [assoc]
  apply next
  intro high
  rw [assoc]
  apply next
  intro z
  rw [assoc]
  apply rounds_eq I
  intro last cs r ok
  rw [assoc]
  apply next
  intro mix
  rw [assoc]
  apply switches_eq I
  intro out rs a good
  let t : InnerTape := ⟨high,z,r,mix,a,m.label 30⟩
  let c := m.cipher
  let clear := c.unmask
  have h : (∀ w, last w = t.terminal I (clear w)) ∧
      cs = t.sc 21 (t.start (clear zeroPads)) (clear zeroPads).rounds :=
    ok t (fun _ _ => rfl)
  have eq := good t (fun _ _ => rfl)
  have output (w : Pads) : Frobenius.result (out w) =
      ⟨(),(t.plan I c).coeff,score gf128Grid (t.plan I c).coins (clear w)⟩ := by
    rw [eq.2 w]
    change Frobenius.result (finish t I 7 (startSwitch I (last w) (clear w) mix) (clear w).frob) = _
    rw [h.1 w]
    have e := terminal t I (clear w)
    rw [(t.public_data I (clear w) c).1,(t.public_data I (clear w) c).2] at e
    exact e
  have scale : (last zeroPads).scale = (SC.suffix 21 (t.plan I c).coins.sc).1 := by
    rw [h.1,← (t.public_data I (clear zeroPads) c).2]
    exact (SC.reverse_replay (InnerTape.src I) InnerTape.replies t.oracle 21
      (t.start (clear zeroPads)) (clear zeroPads).rounds).1.trans (one_mul _)
  have coins : (⟨z.val,cs,mix,rs⟩ : Coins) = (t.plan I c).coins := by
    rw [h.2,eq.1]
    exact (t.public_data I (clear zeroPads) c).2
  have coeff : (out zeroPads).q (0 : Fin 1) = (t.plan I c).coeff :=
    congrArg Drift.Binary.Functional.coeff (output zeroPads)
  have target : (fun w => (out w).c (0 : Fin 1)) =
      (fun w => score gf128Grid (t.plan I c).coins (clear w)) :=
    funext fun w => congrArg Drift.Binary.Functional.value (output w)
  dsimp only
  rw [coins,coeff,target,scale]
  rfl

end Review
