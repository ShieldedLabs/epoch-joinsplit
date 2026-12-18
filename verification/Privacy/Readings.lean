import Privacy.Sender
import Privacy.Backwards

/-! Every opening stays zero when its lanes are folded. At a fixed exit
the odd coefficients are precisely the local prefix supplied to the solver. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.Fold
open Concrete Offline Ironwood.Coding Ironwood.Commitment.Address
open scoped Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {s : Outer.Schedule} {p : Plan} {w : Masks} {d n : ℕ} {c : Claim}

def slice (s : Outer.Schedule) (p : Plan) (w : Masks) (d width l : ℕ) : s.Column F :=
  fun j => state p w d ((index _ j).val * width + l)

def Silent (sites : Sites s) (p : Plan) (w : Masks) (d width : ℕ) :=
  ∀ l, l < width → ∀ q, sites.code.encode (slice s p w d width l) (sites.sample q) = 0

theorem Silent.start {t : Input s} {a : Coins s} (match' : Matches p w d t)
    (h : (disclose a t (scatter w)).1 = 0) :
    Silent ⟨a.code,a.sample⟩ p w d (2^s.shape.depth) := by
  intro l hl q
  let b := (index s.shape.depth).symm ⟨l,hl⟩
  have e := congrFun (congrFun h q) b
  change a.code.encode (t (scatter w) b) (addr _ ((addr _).symm (a.sample q))) = 0 at e
  rw [(addr s.logN).apply_symm_apply (a.sample q)] at e
  have col : t (scatter w) b = slice s p w d (2^s.shape.depth) l := by
    funext j
    rw [match']
    simp [flat,slice,b]
  rw [col] at e
  exact e

theorem Silent.down {a : Sites s} (h : Silent a p w d (2*n)) : Silent a p w (d+1) n := by
  intro l hl q
  let f := slice s p w d (2*n)
  let r := challenge p d
  have eq : slice s p w (d+1) n l = (1-r) • f (2*l) + r • f (2*l+1) := by
    funext b
    simp only [f,r,slice,state,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    congr 3 <;> ring
  rw [eq,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    show a.code.encode (f (2*l)) (a.sample q) = 0 from h _ (by omega) _,
    show a.code.encode (f (2*l+1)) (a.sample q) = 0 from h _ (by omega) _]
  simp

-- Unfold one factor on the left for each application of Silent.down.
private def twoPow : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 * twoPow k

structure Opened (p : Plan) (w : Masks) : Prop where
  first : Silent ⟨p.first.code,p.first.sample⟩ p w 0 (twoPow 4)
  second : Silent ⟨p.second.code,p.second.sample⟩ p w 4 (twoPow 4)
  third : Silent ⟨p.third.code,p.third.sample⟩ p w 8 (twoPow 5)

theorem opened (h : p.view (scatter w) = 0) : Opened p w :=
  ⟨Silent.start (start p w) (congrArg (fun y : View => y.2.1.1) h),
   Silent.start (middle p w) (congrArg (fun y : View => y.2.2.1.1) h),
   Silent.start (last p w) (congrArg (fun y : View => y.2.2.2.1.1) h)⟩

variable {i : Fin 13} {v : Fin (recovery i).prefixSize → F}

theorem odd (eq : Equations p c) (h : layerMap p i.val w = layerMap p i.val (change i p v))
    (a : ℕ) : state p w i.val (2*a+1) = if e : a < (recovery i).prefixSize then v ⟨a,e⟩ else 0 := by
  change state p w i.val = state p (change i p v) i.val at h
  rw [h]
  split
  · rename_i e
    exact (endpoint i v p 1 ⟨a,e⟩).trans
      (change_effect i p v ⟨a,e⟩ (scale_ne eq i.isLt.le) (regular eq i)).1
  · exact outside i v p _ (by omega)

theorem oddLane (eq : Equations p c) (h : layerMap p i.val w = layerMap p i.val (change i p v))
    (l : Lanes i) :
    padded (s := stage i) (grid i v l) =
      slice (stage i) p w i.val (2*(recovery i).width) (2*l.val+1) := by
  funext j
  let k := (index (stage i).shape.m j).val
  change _ = state p w i.val (k * (2*(recovery i).width) + (2*l.val+1))
  rw [show k * (2*(recovery i).width) + (2*l.val+1) = 2*(l.val + (recovery i).width*k)+1 by ring,
    odd eq h]
  unfold padded
  split
  · rename_i lt
    let a := addressOf i (⟨k,lt⟩,l)
    rw [dite_eq_left (show l.val + (recovery i).width*k < _ from a.isLt)]
    rfl
  · rename_i ge
    have le := Nat.mul_le_mul_right (recovery i).width (not_lt.mp ge)
    rw [(dimensions i).2.2.2,Nat.mul_comm k] at le
    rw [dite_eq_right (not_lt.mpr (le.trans (Nat.le_add_left _ l.val)))]

variable {o : Sender} {z : Draws OOD.count}

/-- Fold-local readings use the actual encoder and positions of the stage. -/
def sitesAt (p : Plan) (i : Fin 13) : Sites (stage i) := by
  unfold stage
  split_ifs
  · exact ⟨p.first.code,p.first.sample⟩
  · exact ⟨p.second.code,p.second.sample⟩
  · exact ⟨p.third.code,p.third.sample⟩

theorem Opened.atFold (op : Opened p w) (i : Fin 13) :
    Silent (sitesAt p i) p w i.val (2*(recovery i).width) := by
  fin_cases i
  · exact op.first
  · exact op.first.down
  · exact op.first.down.down
  · exact op.first.down.down.down
  · exact op.second
  · exact op.second.down
  · exact op.second.down.down
  · exact op.second.down.down.down
  · exact op.third
  · exact op.third.down
  · exact op.third.down.down
  · exact op.third.down.down.down
  · exact op.third.down.down.down.down

theorem current_zero (eq : Equations p c) (op : Opened p w)
    (h : layerMap p i.val w = layerMap p i.val (change i p v)) :
    openings (sitesAt p i) (grid i v) = 0 := by
  funext l q
  change (sitesAt p i).code.encode (padded (grid i v l)) ((sitesAt p i).sample q) = 0
  rw [oddLane eq h]
  exact op.atFold i _ (by have := l.isLt; omega) q

theorem standardSites (o : Sender) (c : Claim) (z : Draws OOD.count) (i : Fin 13) :
    sitesAt (o.plan c z) i = ⟨(profile i).val,o.sample i⟩ := by
  fin_cases i <;> rfl

theorem new_zero (pass : o.Pass c z) (op : Opened (o.plan c z) w)
    (h : layerMap (o.plan c z) i.val w = layerMap (o.plan c z) i.val (change i (o.plan c z) v)) :
    openings ⟨(profile i).val,o.sample i⟩ (grid i v) = 0 := by
  rw [← standardSites o c z]
  exact current_zero (o.equations c pass) op h

-- Keep the basis application opaque during the three stage specializations.
private structure ZeroAt (code : Outer.RS.Code s F) (col : s.Column F) (k : ℕ) : Prop where
  eq : (code.basis col).val.coeff k = 0

private theorem lane_zero (a : Coins s) {t : Input s} (m : Matches p w d t)
    (j : Fin (2^s.shape.depth)) (k : ℕ) (h : (lane a t (scatter w) j).coeff k = 0) :
    ZeroAt a.code (slice s p w d (2^s.shape.depth) j.val) k := by
  constructor
  have e : t (scatter w) ((index _).symm j) = slice s p w d (2^s.shape.depth) j.val := by
    funext k
    rw [m]
    simp [flat,slice]
  rwa [lane,e] at h

private theorem boundary (l : Block.Reserved i) : i = 0 ∨ i = 4 ∨ i = 8 := by
  have lt := l.property.trans_lt l.val.isLt
  exact (show ∀ j : Fin 13, (recovery j).lanes < (recovery j).width →
    j = 0 ∨ j = 4 ∨ j = 8 by decide +kernel) i lt

private theorem tails_zero (h : (output p w).2 = 0) :
    (∀ (j : Fin 3) (k : Fin 9), ZeroAt p.first.code (slice S₁ p w 0 16 (smallLane j).val) (56+k.val)) ∧
    (∀ (j : Fin 3) (k : Fin 27), ZeroAt p.second.code (slice S₂ p w 4 16 (smallLane j).val) (38+k.val)) ∧
    (∀ (j : Fin 3) (k : Fin 6), ZeroAt p.third.code (slice S₃ p w 8 32 (largeLane j).val) (11+k.val)) :=
  ⟨fun j k => lane_zero p.first (start p w) (smallLane j) (S₁.queries+k.val)
     (congrFun (congrFun (congrArg Prod.fst h) j) k),
   fun j k => lane_zero p.second (middle p w) (smallLane j) (S₂.queries+k.val)
     (congrFun (congrFun (congrArg Prod.fst (congrArg Prod.snd h)) j) k),
   fun j k => lane_zero p.third (last p w) (largeLane j) (S₃.queries+k.val)
     (congrFun (congrFun (congrArg Prod.snd (congrArg Prod.snd h)) j) k)⟩

/-- The three reserved odd lanes occur only at stage entry.
Their indices in the odd half start at 5, 5 and 13 respectively. -/
theorem reserved (eq : Equations p c) (tails : (output p w).2 = 0)
    (h : layerMap p i.val w = layerMap p i.val (change i p v))
    (l : Block.Reserved i) (k : Fin (extra i)) :
    (readings (sitesAt p i) (extra i) (grid i v l.val)).2 k = 0 := by
  change ((sitesAt p i).code.basis (padded (grid i v l.val))).val.coeff _ = 0
  rw [oddLane eq h]
  apply ZeroAt.eq
  rcases boundary l with rfl | rfl | rfl
  · have lo : 5 ≤ l.val.val := l.property
    have hi : l.val.val < 8 := l.val.isLt
    let j : Fin 3 := ⟨l.val.val-5,by omega⟩
    rw [← show (smallLane j).val = 2*l.val.val+1 by simp [smallLane,j]; omega]
    exact (tails_zero tails).1 j k
  · have lo : 5 ≤ l.val.val := l.property
    have hi : l.val.val < 8 := l.val.isLt
    let j : Fin 3 := ⟨l.val.val-5,by omega⟩
    rw [← show (smallLane j).val = 2*l.val.val+1 by simp [smallLane,j]; omega]
    exact (tails_zero tails).2.1 j k
  · have lo : 13 ≤ l.val.val := l.property
    have hi : l.val.val < 16 := l.val.isLt
    let j : Fin 3 := ⟨l.val.val-13,by omega⟩
    rw [← show (largeLane j).val = 2*l.val.val+1 by simp [largeLane,j]; omega]
    exact (tails_zero tails).2.2 j k

theorem tail_zero (pass : o.Pass c z) (tails : (output (o.plan c z) w).2 = 0)
    (h : layerMap (o.plan c z) i.val w = layerMap (o.plan c z) i.val (change i (o.plan c z) v))
    (l : Block.Reserved i) (k : Fin (extra i)) :
    (readings ⟨(profile i).val,o.sample i⟩ (extra i) (grid i v l.val)).2 k = 0 := by
  rw [← standardSites o c z]
  exact reserved (o.equations c pass) tails h l k

end Ironwood.Privacy.RS.Query.Fold
