import Privacy.Probes

/-! Index the OOD draws in send order. Every point is an interval of
the same tape. Projecting drops a coordinate at the front, so the end
of the interval is unchanged across folds and stage boundaries. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.OOD
open Fold Concrete DriftLab.Binary
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

def start (i : ℕ) := if i < 4 then 0 else if i < 8 then 4 else 8

def anchors (i : ℕ) :=
  if i < 4 then S₁.shape.anchors else if i < 8 then S₂.shape.anchors else S₃.shape.anchors

def fresh (i : ℕ) :=
  if i < 4 then S₁.shape.fresh (3-i)
  else if i < 8 then S₂.shape.fresh (7-i) else S₃.shape.fresh (12-i)

def entry (i : ℕ) := if start i = i then anchors i else 0

def cursor : ℕ → ℕ
  | 0 => 0
  | i+1 => cursor i + entry i * (20-i) + fresh i * (19-i)

abbrev count := 1041

theorem total : cursor 13 = count := by decide +kernel

def anchorEnd (i j : ℕ) := cursor (start i) + (j+1) * (20-start i)
def freshEnd (i j : ℕ) := cursor i + entry i * (20-i) + (j+1) * (19-i)

structure Origin where
  fromFold : ℕ
  anchor : Bool
  point : ℕ

def Origin.stop (t : Origin) :=
  if t.anchor then anchorEnd t.fromFold t.point else freshEnd t.fromFold t.point

/-- Within the stage carry the previous fresh points. At a stage
boundary carry its projected anchors as well. -/
def origin (i j : ℕ) : Origin :=
  if j < anchors i then ⟨i,true,j⟩
  else if j < anchors i + fresh i then ⟨i,false,j-anchors i⟩
  else
    let k := j - (anchors i + fresh i)
    if k < fresh (i-1) then ⟨i-1,false,k⟩ else ⟨i-1,true,k-fresh (i-1)⟩

def Origin.Valid (t : Origin) (i : ℕ) : Prop :=
  (t.fromFold = i ∨ t.fromFold+1 = i) ∧
  t.point < (if t.anchor then anchors t.fromFold else fresh t.fromFold) ∧
  19-t.fromFold ≤ t.stop ∧ t.stop ≤ count

instance (t : Origin) (i : ℕ) : Decidable (t.Valid i) := by unfold Origin.Valid; infer_instance

variable (i : Fin 13)

abbrev Probe (i : Fin 13) := Fin (recovery i).probes
abbrev Bit (i : Fin 13) := Fin (recovery i).bits

def offset (j : Probe i) := (origin i.val j.val).stop - (19-i.val)

theorem valid : (recovery i).bits ≤ 19-i.val ∧
    ∀ j : Probe i, (origin i.val j.val).Valid i.val := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem separate : ∀ j k : Probe i, j = k ∨
    offset i j + (recovery i).bits ≤ offset i k ∨ offset i k + (recovery i).bits ≤ offset i j := by
  fin_cases i <;> decide +kernel

def slot (u : Probe i × Bit i) : Fin count :=
  ⟨offset i u.1 + u.2.val,by
    have fit := (valid i).1
    have t := (valid i).2 u.1
    unfold Origin.Valid at t
    unfold offset
    omega⟩

def labels : Fin ((recovery i).probes * (recovery i).bits) ↪ Fin count :=
  finProdFinEquiv.symm.toEmbedding.trans ⟨slot i,by
    rintro ⟨j,x⟩ ⟨k,y⟩ eq
    have h : offset i j + x.val = offset i k + y.val := congrArg Fin.val eq
    rcases separate i j k with rfl|l|l
    · exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel h))
    · omega
    · omega⟩

def block (pos : Positions i) : Block count i := ⟨pos,labels i⟩

def stream (x : Crossing.Input count) (j : ℕ) : F :=
  if h : j < count then x ⟨j,h⟩ else 0

def suffix (x : ℕ → F) (stop len : ℕ) := fun k : Fin len => x (stop - (len-k.val))

def point (x : ℕ → F) (stop : ℕ) (m l : ℕ) : Point F m l :=
  (suffix x (stop-m) l,suffix x stop m)

def entryPoints (s : Outer.Schedule) (x : ℕ → F) (d : ℕ) :=
  fun j : Fin s.shape.anchors => point x (anchorEnd d j.val) s.shape.m s.shape.depth

def freshPoints (s : Outer.Schedule) (x : ℕ → F) (d : ℕ) :=
  fun (k : Fin s.shape.depth) (j : Fin (s.shape.fresh k.val)) =>
    point x (freshEnd (depth (s := s) d k) j.val) s.shape.m k.val

variable {s : Outer.Schedule} {d : ℕ} {p : Plan} {x : ℕ → F} {c : Coins s} {t : Input s}

def Assigned (x : ℕ → F) (p : Plan) : Prop :=
  ∀ {s : Outer.Schedule} {d : ℕ} {c : Coins s} {t : Input s}, AtStage p d c t →
    c.anchors = entryPoints s x d ∧ c.fresh = freshPoints s x d

theorem flatten {m l stop : ℕ} :
    Fin.append (point x stop m l).1 (point x stop m l).2 = suffix x stop (l+m) := by
  funext j
  cases j using Fin.addCases <;> simp [point,suffix] <;> congr 1 <;> omega

private theorem trim {m l stop k : ℕ} (hk : k ≤ l) :
    suffixPoint (point x stop m l) hk = point x stop m k := by
  refine Prod.ext (funext fun j => ?_) rfl
  simp only [suffixPoint,point,suffix]
  apply congrArg x
  omega

private def Observed (p : Plan) (x : ℕ → F) (i stop : ℕ) :=
  Asked p i (suffix x stop (19-i))

private theorem observed (h : Assigned x p) (i : Fin 13) (b : Bool) (j : ℕ)
    (lt : j < if b then anchors i.val else fresh i.val) :
    Observed p x i.val (Origin.stop ⟨i.val,b,j⟩) := by
  have step {s : Outer.Schedule} {d : ℕ} {c : Coins s} {t : Input s}
      (a : AtStage p d c t) (k : Fin s.shape.depth)
      (e : depth (s := s) d k = i.val) (ha : anchors i.val = s.shape.anchors)
      (hf : fresh i.val = s.shape.fresh k.val) : Observed p x i.val (Origin.stop ⟨i.val,b,j⟩) := by
    have width : k.val+s.shape.m = 19-i.val := by rw [← e]; cases a <;> fin_cases k <;> rfl
    unfold Observed
    rw [← width]
    cases b
    · have hj : j < fresh i.val := lt
      let q := c.fresh k ⟨j,hf ▸ hj⟩
      have f := Asked.point a (k := k) (q := q) (Or.inr ⟨_,rfl⟩)
      simpa [q,(h a).2,freshPoints,flatten,e,Origin.stop] using f
    · have hj : j < anchors i.val := lt
      have same : start d = start i.val := by rw [← e]; cases a <;> fin_cases k <;> rfl
      let q := suffixPoint (c.anchors ⟨j,ha ▸ hj⟩) k.isLt.le
      have f := Asked.point a (k := k) (q := q) (Or.inl ⟨_,rfl⟩)
      simpa [q,(h a).1,entryPoints,trim,flatten,e,Origin.stop,anchorEnd,same] using f
  by_cases h₁ : i.val < 4
  · refine step .first ⟨3-i.val,by change 3-i.val < 4; omega⟩ ?_ ?_ ?_
    · change 0+(4-(3-i.val+1)) = i.val; omega
    all_goals simp [anchors,fresh,h₁]
  by_cases h₂ : i.val < 8
  · refine step .second ⟨7-i.val,by change 7-i.val < 4; omega⟩ ?_ ?_ ?_
    · change 4+(4-(7-i.val+1)) = i.val; omega
    all_goals simp [anchors,fresh,h₁,h₂]
  refine step .third ⟨12-i.val,by change 12-i.val < 5; omega⟩ ?_ ?_ ?_
  · change 8+(5-(12-i.val+1)) = i.val; omega
  all_goals simp [anchors,fresh,h₁,h₂]

variable (z : Draws count)

def draws := stream (Draws.ordinary z)

def Carried (p : Plan) : Prop :=
  ∀ i (j : Probe i), (origin i.val j.val).fromFold + 1 = i.val →
    draws z (offset i j - 1) ≠ (round i p).1

def Regular (p : Plan) :=
  (∀ j : Fin count, Draws.ordinary z j ≠ 1) ∧ Carried z p

/-- Only coordinates beyond the mask prefix multiply the whole reading
by a common factor. They stay at the end when a point is projected. -/
def High : Prop :=
  ∀ i (j : Probe i) (k : Fin (19-i.val)), (recovery i).bits ≤ k.val →
    draws z ((origin i.val j.val).stop - (19-i.val-k.val)) ≠ 1

private theorem atBit (i : Fin 13) (pos : Positions i) (j : Probe i) (k : Bit i) :
    (block i pos).point z j k = draws z (offset i j + k.val) := by
  have h : offset i j + k.val < count := (slot i (j,k)).isLt
  simp [draws,stream,h,Block.point,Block.labels,block,labels,Draws.ordinary]
  rfl

theorem sourcesOfHigh (h : Assigned (draws z) p) (high : High z) (carry : Carried z p)
    (i : Fin 13) (pos : Positions i) : (block i pos).Sources p z := by
  intro j
  let a := origin i.val j.val
  obtain ⟨size,check⟩ := valid i
  obtain ⟨when_,lt,lo,hi⟩ := check j
  change a.fromFold = i.val ∨ a.fromFold+1 = i.val at when_
  change 19-a.fromFold ≤ a.stop at lo
  change a.stop ≤ count at hi
  have read : Observed p (draws z) a.fromFold a.stop :=
    observed h ⟨a.fromFold,by omega⟩ a.anchor a.point lt
  have match_ : Evaluation.Matches ((block i pos).point z j)
      (suffix (draws z) a.stop (19-i.val)) := by
    refine ⟨size,?_,?_⟩
    · intro k
      rw [atBit]
      simp only [suffix,Fin.val_castLE,offset]
      apply congrArg (draws z)
      change _ = a.stop - (19-i.val) + k.val
      omega
    exact high i j
  rcases when_ with now|prev
  · rw [now] at read
    exact .inl ⟨_,_,read,match_⟩
  · unfold Observed at read
    rw [show 19-a.fromFold = 19-i.val+1 by omega] at read
    refine .inr ⟨a.fromFold,_,_,prev.symm,read,?_,?_⟩
    · simpa [suffix,offset,a,Nat.sub_sub] using carry i j prev
    · have tail : Fin.tail (suffix (draws z) a.stop (19-i.val+1)) =
          suffix (draws z) a.stop (19-i.val) := by
        funext k
        simp only [Fin.tail_def,suffix,Fin.val_succ]
        apply congrArg (draws z)
        omega
      rwa [tail]

theorem sources (h : Assigned (draws z) p) (ok : Regular z p)
    (i : Fin 13) (pos : Positions i) : (block i pos).Sources p z := by
  refine sourcesOfHigh z h ?_ ok.2 i pos
  intro r j k _
  have hi : (origin r.val j.val).stop ≤ count := ((valid r).2 j).2.2.2
  have positive : 0 < count := by decide
  have bound : (origin r.val j.val).stop - (19-r.val-k.val) < count := by omega
  simp only [draws,stream,dite_eq_left bound]
  exact ok.1 _

end Ironwood.Privacy.RS.Query.OOD
