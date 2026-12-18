import Review.Challenges.TestBound
import Review.Challenges.TestLoss

/-! Recover the public terminal rank test and carried point tests on the
same uniform tape used by the sender. No independence between tests
is needed. -/
noncomputable section
namespace Review.Fields.Tests
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 650000
open Query Drift.Coding
attribute [local irreducible] Finset.expect
open Outer.Terminal

private theorem terminalHead (c : Concrete.Coins S₃)
    (ok : Review.Sender.regularAt c.anchors (c.fresh ⟨0,by decide⟩)) : Offline.Head c := by
  intro t tail pins fresh
  have endZero : (Terminal.split t).2 = 0 := funext tail
  have reconstruct : join (Terminal.split t).1 0 = t := by
    rw [← endZero,join_split]
  have zero : join (0 : Terminal.Head F) 0 = 0 := by
    simpa only [show Terminal.split (0 : Column F) = (0,0) from rfl] using join_split (0 : Column F)
  have start : (Terminal.split t).1 = 0 := by
    apply ok.injective
    funext i
    change eval _ (join (Terminal.split t).1 0) = eval _ (join (0 : Terminal.Head F) 0)
    rw [reconstruct,zero]
    have ez (x : Point F 7 0) : eval x 0 = 0 := by simp [eval]
    rw [ez]
    cases i with
    | inl j =>
      have h : suffixPoint (c.anchors j) (Nat.zero_le _) =
          ((Fin.elim0 : Fin 0 → F),(c.anchors j).2) := Prod.ext (Subsingleton.elim _ _) rfl
      simpa only [h] using! pins j
    | inr j => exact fresh j
  rw [← reconstruct,start,zero]

theorem headBound (o : Query.Sender) (c : Concrete.Claim) :
    Bound (fun z => Offline.Head (o.plan c z).third) 224 := by
  let data := fun (z : Draws OOD.count) => (PointDraw.unpack (Draws.ordinary z)).2.2
  suffices h : Bound (fun z => Review.Sender.regularAt (data z).1 ((data z).2 ⟨0,by decide⟩)) 224 from
    h.weaken (fun z ok => terminalHead _ ok)
  unfold Bound
  rw [PointDraw.allDraws]
  simp only [data,PointDraw.blocks,Fintype.expect_const]
  rw [← univ_product_univ,expect_product]
  let D := fun i : Fin S₃.shape.depth => Points F S₃.shape i.val
  have event (p : Pins F S₃.shape) (z : Points F S₃.shape 0) :
      miss (Review.Sender.regularAt p z) =
        if ¬ Review.Sender.regularAt p z then (1:ℝ) else 0 := by
    by_cases ok : Review.Sender.regularAt p z <;> simp [miss,ok]
  refine le_trans ?_ (by simpa only [Nat.cast_ofNat] using Review.Sender.irregular)
  apply expect_le_expect
  intro p _
  refine (Bound.marginal (D := D) ⟨0,by decide⟩
    (fun z => miss (Review.Sender.regularAt p z))).le.trans ?_
  exact le_of_eq (expect_congr rfl fun z _ => event p z)

private theorem atDraw (j : Fin (2696+(OOD.count+1))) (a : F) :
    Bound (fun z : Draws OOD.count => z j ≠ a) 1 :=
  Bound.atIndex (D := fun _ => F) j (Bound.avoid a)

/-- Only probes inherited from the preceding fold compare a head
with the new challenge. The other 200 probes impose no such test. -/
private abbrev Carried := {k : (i : Fin 13) × OOD.Probe i //
  (OOD.origin k.1.val k.2.val).fromFold + 1 = k.1.val}

private theorem pointCount : Fintype.card Carried = 48 := by
  decide +kernel

variable (o : Query.Sender) (c : Concrete.Claim)

private theorem fixedRound (i : Fin 13) (z : Draws OOD.count) :
    (Fold.round i (o.plan c z)).1 = (Fold.round i (o.plan c 0)).1 := by
  unfold Fold.round
  split_ifs <;> simp only [Fold.layer,Sender.plan,prepare,Fold.install,
    Fold.attach,Sender.base,Sender.withCodes,Sender.stage]

private theorem carried (r : Fin 13 → F) (i : Fin 13) (j : OOD.Probe i) :
    Bound (fun z => (OOD.origin i.val j.val).fromFold + 1 = i.val →
      OOD.draws z (OOD.offset i j - 1) ≠ r i) 1 := by
  have lt : OOD.offset i j - 1 < OOD.count := by
    have h := (OOD.valid i).2 j
    unfold OOD.Origin.Valid at h
    unfold OOD.offset
    omega
  refine (atDraw (Fin.natAdd _ (Fin.castSucc ⟨_,lt⟩)) (r i)).weaken ?_
  intro z good _
  rw [OOD.draws,OOD.stream,dite_eq_left lt]
  exact good

theorem scalarPointsAt {I : Type} [Fintype I] (pick : I → Fin OOD.count) (r : Fin 13 → F) :
    Bound (fun z => Draws.alpha z ≠ 0 ∧
      (∀ i, Draws.ordinary z (pick i) ≠ 1) ∧ ∀ i (j : OOD.Probe i),
        (OOD.origin i.val j.val).fromFold + 1 = i.val → OOD.draws z (OOD.offset i j - 1) ≠ r i)
      (1 + (Fintype.card I + 48)) := by
  have alpha := atDraw (Fin.natAdd _ (Fin.last OOD.count)) 0
  have ones := Bound.all (fun j : I => fun z : Draws OOD.count =>
      Draws.ordinary z (pick j) ≠ 1) (fun j => atDraw (Fin.natAdd _ (pick j).castSucc) 1)
  have pairs := Bound.all (I := Carried)
    (fun k z => OOD.draws z (OOD.offset k.val.1 k.val.2 - 1) ≠ r k.val.1)
    (fun k => (carried r k.val.1 k.val.2).weaken (fun _ h => h k.property))
  rw [pointCount] at pairs
  rw [mul_one] at ones
  refine (alpha.both (ones.both pairs)).weaken ?_
  rintro z ⟨a,b,d⟩
  exact ⟨a,b,fun i j prev => d ⟨⟨i,j⟩,prev⟩⟩

theorem scalarPoints :
    Bound (fun z => Draws.alpha z ≠ 0 ∧ OOD.Regular z (o.plan c z)) 1090 := by
  have h := scalarPointsAt id (fun i => (Fold.round i (o.plan c 0)).1)
  rw [Fintype.card_fin] at h
  refine h.weaken ?_
  rintro z ⟨a,b,d⟩
  refine ⟨a,b,?_⟩
  intro i j prev
  rw [fixedRound]
  exact d i j prev

theorem points :
    Bound (fun z => Draws.alpha z ≠ 0 ∧ OOD.Regular z (o.plan c z) ∧
      Offline.Head (o.plan c z).third) 1314 :=
  ((scalarPoints o c).both (headBound o c)).weaken fun _ h => ⟨h.1.1,h.1.2,h.2⟩

end Review.Fields.Tests
