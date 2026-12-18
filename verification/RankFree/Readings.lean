import RankFree.ShearedCode
import Privacy.Query

/-! At a fixed exit both children are determined by the odd one. Use
the full inherited reading, without dividing by its first RS coordinate.
The shear does not touch any of the short local mask polynomials. -/
noncomputable section
namespace Review.LinkShear
open Ironwood Privacy.RS Privacy.RS.Offline Privacy.RS.Concrete Query Query.Fold
open Ironwood.Coding Outer
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {c : Claim} {p : Plan} {w : Masks} {i : Fin 13}
    {v : Fin (recovery i).prefixSize → F} {s : Schedule}

theorem fixedExit (eq : Equations p c)
    (h : layerMap p i.val w = layerMap p i.val (Fold.change i p v)) :
    columnAt i s (round i p).1 (grid i v) = slice s p w i.val 1 0 := by
  funext b
  let n := (index _ b).val
  change state p w i.val = state p (Fold.change i p v) i.val at h
  simp only [slice,mul_one,add_zero,h,columnAt,LinearMap.pi_apply]
  split
  · rename_i short
    let a : Fin (recovery i).prefixSize := ⟨n/2,short⟩
    have step (j : Fin 2) :
        state p (Fold.change i p v) i.val (2*a.val+j.val) =
          if j = 0 then -(round i p).1 / (1-(round i p).1) * v a else v a := by
      rw [endpoint]
      simp only [Fold.change,(pair i).injective.extend_apply]
      exact mul_div_cancel₀ _ (show gain i p ≠ 0 from scale_ne eq i.isLt.le)
    have atSlot : grid i v ((addressOf i).symm a).2 ((addressOf i).symm a).1 = v a := by
      simp [grid]
    split
    · rename_i odd
      have e : 2*a.val+(1 : Fin 2).val = n := by change 2*(n/2)+1=n; change n%2=1 at odd; omega
      have z := step 1
      rw [e,ite_eq_right (by decide)] at z
      exact atSlot.trans z.symm
    · rename_i even
      have e : 2*a.val+(0 : Fin 2).val = n := by change 2*(n/2)+0=n; change n%2≠1 at even; omega
      have z := step 0
      rw [e,ite_eq_left rfl] at z
      exact (congrArg (fun x => -(round i p).1 / (1-(round i p).1) * x) atSlot).trans z.symm
  · exact (outside i v p _ (by omega)).symm

theorem previous (eq : Equations p c)
    (h : layerMap p i.val w = layerMap p i.val (Fold.change i p v))
    (d : Sites s) (sil : Silent d p w i.val 1) :
    inherited i d.code d.sample (round i p).1 (grid i v) = 0 := by
  funext j
  change d.code.encode (columnAt i s (round i p).1 (grid i v)) (d.sample j) = 0
  rw [fixedExit eq h]
  exact sil 0 (by decide) j

variable (o : Query.Sender) (a : F) (claim : Claim)
abbrev plan := prepare (o.withCodes claim (setup a).first (setup a).second)

def old : (i : Fin 13) → Grid i →ₗ[F] (Fin (Fold.inherited i) → F)
  | ⟨4,_⟩ => inherited 4 (setup a).first o.samples.1 (o.second.r ⟨3,by decide⟩)
  | ⟨8,_⟩ => inherited 8 (setup a).second o.samples.2.1 (o.third.r ⟨4,by decide⟩)
  | _ => 0

def covers := good a o.samples (o.second.r ⟨3,by decide⟩) (o.third.r ⟨4,by decide⟩)

def blocks (ok : covers o a) (i : Fin 13) : Block OOD.count i :=
  OOD.block i ⟨o.sample i,old o a i,by
    by_cases hb : i = 4 ∨ i = 8
    · rcases hb with rfl|rfl
      · intro y
        obtain ⟨x,lo,op,eq⟩ := ok.1 y
        refine ⟨x,lo,?_,eq⟩
        funext l j
        have same := (encode second secondLow a RS.secondary (padded (x l))).trans
          (congrArg RS.secondary.encode (middle a (x l)))
        exact (congrFun same.symm (o.samples.2.1 j)).trans (congrFun (congrFun op l) j)
      · exact ok.2
    push Not at hb
    have empty : Fold.inherited i = 0 := by
      rw [Fold.inherited,ite_eq_right (show i.val ≠ 4 from fun e => hb.1 (Fin.ext e)),
        ite_eq_right (show i.val ≠ 8 from fun e => hb.2 (Fin.ext e))]
    let : IsEmpty (Fin (Fold.inherited i)) := by rw [empty]; infer_instance
    intro y
    refine ⟨0,fun _ _ _ => rfl,?_,funext fun j => isEmptyElim j⟩
    exact add_left_cancel (by rw [← openings_add _ 0 0,add_zero,add_zero])⟩


private theorem short {n : ℕ} (t : Fin s.queries ↪ Pivot i) (fit : fitsSource t s.queries)
    (base : RS.Code s F) (xs : Query.Sample s) (v : Fin (s.queries + n) → F)
    (high : fitsSource t (s.queries + n)) :
    Offline.readings ⟨code t fit a base,xs⟩ n v = Offline.readings ⟨base,xs⟩ n v := by
  have e := unchanged t fit high a v
  apply Prod.ext
  · exact funext fun j => congrFun ((encode t fit a base (padded v)).trans
      (congrArg base.encode e)) (xs j)
  exact congrArg (fun u => fun j : Fin n => (base.basis u).val.coeff (s.queries+j.val)) e

variable {z : Draws OOD.count}

private theorem same (i : Fin 13) (x : Fin (Height i) → F) :
    Offline.readings (sitesAt (plan o a claim z) i) (extra i) x =
      Offline.readings ⟨(profile i).val,o.sample i⟩ (extra i) x := by
  fin_cases i
  · exact short (n := 9) a first firstFits RS.primary o.samples.1 x (by decide +kernel)
  · exact short (n := 9) a first firstFits RS.primary o.samples.1 x (by decide +kernel)
  · exact short (n := 9) a first firstFits RS.primary o.samples.1 x (by decide +kernel)
  · exact short (n := 13) a first firstFits RS.primary o.samples.1 x (by decide +kernel)
  all_goals first
    | exact short (n := 27) a second secondLow RS.secondary o.samples.2.1 x secondFits
    | rfl

private theorem oldZero (eq : Equations (plan o a claim z) claim)
    (op : Opened (plan o a claim z) w)
    (h : layerMap (plan o a claim z) i.val w =
      layerMap (plan o a claim z) i.val (Fold.change i (plan o a claim z) v)) :
    old o a i (grid i v) = 0 := by
  by_cases hb : i = 4 ∨ i = 8
  · rcases hb with rfl|rfl
    · rw [show old o a 4 = inherited 4 (setup a).first o.samples.1 (o.second.r ⟨3,by decide⟩) from rfl]
      exact previous eq h ⟨(setup a).first,o.samples.1⟩ op.first.down.down.down.down
    · rw [show old o a 8 = inherited 8 (setup a).second o.samples.2.1 (o.third.r ⟨4,by decide⟩) from rfl]
      exact previous eq h ⟨(setup a).second,o.samples.2.1⟩ op.second.down.down.down.down
  push Not at hb
  have size : Fold.inherited i = 0 := by
    rw [Fold.inherited,ite_eq_right (show i.val ≠ 4 from fun e => hb.1 (Fin.ext e)),
      ite_eq_right (show i.val ≠ 8 from fun e => hb.2 (Fin.ext e))]
  funext q
  exact False.elim ((Nat.not_lt_zero _) (q.isLt.trans_eq size))

theorem localZero (ok : covers o a) (eq : Equations (plan o a claim z) claim) :
    LocalZero (blocks o a ok) (plan o a claim z) := by
  intro w view tails i v h
  have op := opened view
  funext j
  rcases j with ⟨l,q⟩ | q | ⟨l,k⟩
  · have e := congrArg Prod.fst (same o a claim (z := z) i (grid i v l))
    exact (congrFun e.symm q).trans (congrFun (congrFun (current_zero eq op h) l) q)
  · exact congrFun (oldZero o a claim eq op h) q
  · have e := congrArg Prod.snd (same o a claim (z := z) i (grid i v l.val))
    exact (congrFun e.symm k).trans (reserved eq tails h l k)

end Review.LinkShear
