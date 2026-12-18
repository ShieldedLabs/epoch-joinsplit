import Review.Sender.InnerProgram

/-! The collected nonces reproduce the verifier's entire inner path,
including the interpretation of the ciphertext at every possible pad. -/
noncomputable section
namespace Review.InnerSender
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 350000
attribute [local irreducible] seek rounds switches

variable (I : Circuit) (bits : Bits) (p : Pads) (h : History)

def read {A : Type} [Add A] {n : ℕ} (m : Messages A n) (mask : Pads → Messages A n)
    (w : Pads) := combine n (combine n m (mask p)) (mask w)

theorem roundsReplay (n : ℕ) (slot : Fin n → Fin 31) (x : Pads → State n) (mask : Pads → Msg n)
    (same : ∀ w, (x w).y = (x zeroPads).y) (r : Rounds n)
    (ok : Pass h (rounds I bits p n slot x mask same) r) :
    Pass h (sumcheck n (fun i => tag (slot i) (r.ids i)) x (read p r.clear mask) same)
      (r.last,r.coins) := by
  induction n with
  | zero =>
    rw [rounds,pass_pure] at ok
    subst r
    rw [sumcheck,pass_pure]
    rfl
  | succ n ih =>
    rw [rounds] at ok
    simp only [pass_bind,pass_pure] at ok
    obtain ⟨⟨j,v⟩,won,t,tail,rfl⟩ := ok
    rw [sumcheck]
    simp only [pass_bind,pass_pure]
    have hit := winner _ _ (by exact of_decide_eq_true rfl) _ _ _ won
    have rest := ih _ _ _ _ _ tail
    refine ⟨v,?_,(t.last,t.coins),?_,rfl⟩
    · exact hit
    · exact rest

theorem switchReplay (packed : Packed) (n : ℕ) (slot : Fin n → Fin 31)
    (x : Pads → FState n) (mask : Pads → Messages GF128 n) (r : Switches n)
    (ok : Pass h (switches p packed n slot x mask) r) :
    Pass h (switch n (fun i => tag (slot i) (r.ids i)) x (read p r.clear mask)) r.coins := by
  induction n with
  | zero =>
    rw [switches,pass_pure] at ok
    subst r
    rw [switch,pass_pure]
  | succ n ih =>
    rw [switches] at ok
    simp only [pass_bind,pass_pure] at ok
    obtain ⟨⟨j,v⟩,won,t,tail,rfl⟩ := ok
    rw [switch]
    simp only [pass_bind,pass_pure]
    have hit := winner _ _ (by exact of_decide_eq_true rfl) _ _ _ won
    have rest := ih _ _ _ _ tail
    exact ⟨v,hit,t.coins,rest,rfl⟩

private theorem packetId (c : Pads) (a b : Nonce) (sc : Fin 21 → Nonce) (k : Nonce) (sw : Fin 7 → Nonce) :
    (⟨c,labels a b sc k sw⟩ : InnerProof).label 0 = tag 0 a := by
  simp only [InnerProof.label,labels,Fin.getElem_fin,Vector.getElem_ofFn]
  rfl

private theorem skipId (c : Pads) (a b : Nonce) (sc : Fin 21 → Nonce) (k : Nonce) (sw : Fin 7 → Nonce) :
    (⟨c,labels a b sc k sw⟩ : InnerProof).label 1 = tag 1 b := by
  simp only [InnerProof.label,labels,Fin.getElem_fin,Vector.getElem_ofFn]
  rfl

private theorem mixId (c : Pads) (a b : Nonce) (sc : Fin 21 → Nonce) (k : Nonce) (sw : Fin 7 → Nonce) :
    (⟨c,labels a b sc k sw⟩ : InnerProof).label 23 = tag 23 k := by
  simp only [InnerProof.label,labels,Fin.getElem_fin,Vector.getElem_ofFn]
  rfl

private theorem scId (c : Pads) (a b : Nonce) (sc : Fin 21 → Nonce) (k : Nonce) (sw : Fin 7 → Nonce) :
    (⟨c,labels a b sc k sw⟩ : InnerProof).scLabel = fun i => tag (scSlot i) (sc i) := by
  funext i
  unfold InnerProof.scLabel
  simp only [InnerProof.label,labels,Fin.getElem_fin,Vector.getElem_ofFn]
  fin_cases i <;> rfl

private theorem switchId (c : Pads) (a b : Nonce) (sc : Fin 21 → Nonce) (k : Nonce) (sw : Fin 7 → Nonce) :
    (⟨c,labels a b sc k sw⟩ : InnerProof).switchLabel = fun i => tag (switchSlot i) (sw i) := by
  funext i
  unfold InnerProof.switchLabel
  simp only [InnerProof.label,labels,Fin.getElem_fin,Vector.getElem_ofFn]
  fin_cases i <;> rfl

theorem replay (m : InnerProof) (plan : Plan) (ok : Pass h (send I bits p) (m,plan)) :
    Pass h (verifyInner I m) plan := by
  simp only [send,pass_bind,pass_pure,Prod.mk.injEq] at ok
  obtain ⟨⟨i,u⟩,hi,⟨j,z⟩,hj,sc,hsc,⟨k,r⟩,hk,sw,hsw,rfl,rfl⟩ := ok
  have first := winner _ _ (by exact of_decide_eq_true rfl) _ _ _ hi
  have second := winner _ _ (by exact of_decide_eq_true rfl) _ _ _ hj
  have round := roundsReplay _ _ _ _ _ _ _ _ _ _ hsc
  have mixHit := winner _ _ (by exact of_decide_eq_true rfl) _ _ _ hk
  have switchHit := switchReplay _ _ _ _ _ _ _ _ hsw
  simp only [verifyInner,packetId,skipId,scId,mixId,switchId,pass_bind,pass_pure]
  refine ⟨u,?_,z,?_,(sc.last,sc.coins),?_,r,?_,sw.coins,?_,rfl⟩
  · exact first
  · exact second
  · exact round
  · exact mixHit
  · exact switchHit

end Review.InnerSender
