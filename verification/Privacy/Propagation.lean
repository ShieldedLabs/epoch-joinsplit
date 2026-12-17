import Privacy.Local

/-! Follow changes of the original mask slots through the actual folds.
Only the address changes at a stage boundary. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.Fold
open Concrete DriftLab.Binary Ironwood.Commitment.Address
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
variable (p : Plan) (w : Masks)

def initial (a : ℕ) : F :=
  if h : a < 128*2^13 ∧ Mask.marked 13 a then
    w (Mask.Weights.order.symm ⟨⟨a,h.1⟩,h.2⟩)
  else 0

def state : ℕ → ℕ → F
  | 0 => initial w
  | d+1 => fun a => (1-challenge p d)*state d (2*a) + challenge p d*state d (2*a+1)

variable {m n b : ℕ}

def Matches (d : ℕ) (t : Layer m n) :=
  ∀ i j, t (scatter w) i j = state p w d (flat i j)

theorem start : Matches p w 0 Plan.start := by
  intro i j
  change Mask.scatter (fun i : Mask.Addresses 16 4 13 => w (Mask.Weights.slot i)) i j = _
  rw [← Mask.Weights.place_eq]
  simp only [state,initial,Mask.Weights.place]
  split <;> rename_i h
  · split
    · rfl
    · rename_i e; exact (e ⟨Mask.Weights.inside i j,h⟩).elim
  · rw [dite_eq_right (fun he => h he.2)]

private theorem down {d : ℕ} {t : Layer m (n+1)} (h : Matches p w d t) :
    Matches p w (d+1) (Mask.folded (challenge p d) t) := by
  intro i j
  simp [Mask.folded,fold,side,state]
  rw [h,h,Ironwood.Commitment.Address.pair,Ironwood.Commitment.Address.pair]
  simp

private theorem through (r : Fin b → F) (k : ℕ) (hk : n+k ≤ b)
    {t : Layer m (n+k)} {d : ℕ} (h : Matches p w d t)
    (order : ∀ l, ∀ hl : l < k, challenge p (d+l) = r ⟨n+(k-1-l),by omega⟩) :
    Matches p w (d+k) (reduce r n k hk t) := by
  induction k generalizing d with
  | zero => exact h
  | succ k ih =>
    rw [reduce,show d+(k+1) = d+1+k by omega]
    apply ih
    · have e : challenge p d = r ⟨n+k,by omega⟩ := by simpa using order 0 (by omega)
      rw [← e]
      exact down p w h
    intro l hl
    rw [show d+1+l = d+(l+1) by omega,order _ (by omega)]
    exact congrArg r (Fin.ext (by simp; omega))

theorem middle : Matches p w 4 p.middle := by
  intro i j
  have e := through p w (n := 0) p.first.r 4 le_rfl (start p w)
    (by intro l hl; simp [challenge,show l < 13 by omega,round,hl]; rfl)
  rw [← Ironwood.Commitment.Address.append]
  exact e Fin.elim0 (Fin.append i j)

theorem last : Matches p w 8 p.last := by
  intro i j
  have e := through p w (n := 0) p.second.r 4 le_rfl (middle p w) (by
    intro l hl
    simp [challenge,show 4+l < 13 by omega,round,show 4+l < 8 by omega,← Nat.sub_sub]; rfl)
  rw [← Ironwood.Commitment.Address.append]
  exact e Fin.elim0 (Fin.append i j)

theorem finalWord : Matches p w 13 p.terminal := by
  apply through p w (n := 0) p.third.r 5 le_rfl (last p w)
  intro l hl
  simp [challenge,show 8+l < 13 by omega,round,show ¬ 8+l < 4 by omega,← Nat.sub_sub]
  rfl

theorem initial_at (q : Mask.Positions 13) :
    initial w q.val.val = w (Mask.Weights.order.symm q) := by
  rcases q with ⟨⟨a,ha⟩,h⟩
  unfold initial
  split
  · rfl
  · rename_i e; exact (e ⟨ha,h⟩).elim

theorem initial_slot (j : Fin 2696) : initial w (Mask.Weights.order j).val.val = w j :=
  (initial_at w (Mask.Weights.order j)).trans (congrArg w (Mask.Weights.order.symm_apply_apply j))

theorem slot_terminal (a : Fin 128) : (Mask.Weights.order (terminal a)).val.val = a.val * 2^13 := by
  exact congrArg (fun j : Mask.Positions 13 => j.val.val)
    (Mask.Weights.order.apply_symm_apply (terminalAddress a))

theorem slot_pair (i : Fin 13) (a : Fin 2 × Fin (recovery i).prefixSize) :
    (Mask.Weights.order (pair i a)).val.val = (2*a.2.val+a.1.val)*2^i.val := by
  exact congrArg (fun j : Mask.Positions 13 => j.val.val)
    (Mask.Weights.order.apply_symm_apply (pairAddress i a))

private theorem support {ι : Type} (e : ι ↪ Fin 2696) (x : ι → F) {a : ℕ}
    (nz : initial (Function.extend e x 0) a ≠ 0) : ∃ j, (Mask.Weights.order (e j)).val.val = a := by
  unfold initial at nz
  split at nz
  · rename_i h
    let t : Mask.Positions 13 := ⟨⟨a,h.1⟩,h.2⟩
    by_cases hit : Mask.Weights.order.symm t ∈ Set.range e
    · obtain ⟨j,hj⟩ := hit
      exact ⟨j,by rw [hj,Mask.Weights.order.apply_symm_apply]⟩
    exact (nz (Function.extend_apply' _ _ _ hit)).elim
  exact (nz rfl).elim

/-- Until depth d, every occupied address is even. Each step contributes
one common multiplier and moves the occupied addresses down by one bit. -/
private theorem sparse (d : ℕ) (h : ∀ a, initial w a ≠ 0 → 2^d ∣ a)
    {k : ℕ} (le : k ≤ d) (a : ℕ) :
    state p w k a = scale p k * initial w (a*2^k) := by
  induction k generalizing a with
  | zero => simp [scale,state]
  | succ k ih =>
    have odd : initial w ((2*a+1)*2^k) = 0 := by
      by_contra nz
      have e := (pow_dvd_pow 2 le).trans (h _ nz)
      rw [pow_succ,Nat.mul_comm (2^k)] at e
      obtain ⟨t,ht⟩ := e
      rw [Nat.mul_right_comm 2] at ht
      have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) ht
      omega
    simp only [state]
    rw [ih (by omega),ih (by omega),odd,mul_zero,mul_zero,add_zero]
    rw [show 2*a*2^k = a*2^(k+1) by ring,scale,scale,Finset.prod_range_succ]
    ring

variable {p} {c : Claim}

private theorem regular (eq : Offline.Equations p c) (i : Fin 13) : (round i p).1 ≠ 1 := by
  unfold round
  split
  · exact (eq.first _).2
  split
  · exact (eq.second _).2
  · exact (eq.third _).2

theorem scale_ne (eq : Offline.Equations p c) {k : ℕ} (hk : k ≤ 13) : scale p k ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have h := (Finset.mem_range.mp hj).trans_le hk
  rw [challenge,dite_eq_left h]
  exact sub_ne_zero.mpr (regular eq _).symm

theorem finish_state (eq : Offline.Equations p c) (x : Fin 128 → F) (a : Fin 128) :
    state p (finish p x) 13 a.val = x a := by
  have h (k) (nz : initial (finish p x) k ≠ 0) : 2^13 ∣ k := by
    obtain ⟨j,hj⟩ := support terminal _ nz
    rw [← hj,slot_terminal]
    exact dvd_mul_left _ _
  rw [sparse p _ _ h le_rfl,← slot_terminal a,initial_slot]
  simp only [finish,terminal.injective.extend_apply,mul_div_cancel₀ _ (scale_ne eq le_rfl)]

variable (i : Fin 13) (v : Fin (recovery i).prefixSize → F)

private theorem atPair (p : Plan) (a : ℕ) :
    state p (change i p v) i.val a =
      gain i p * initial (change i p v) (a*2^i.val) := by
  apply sparse p _ i.val _ le_rfl
  intro k nz
  obtain ⟨j,hj⟩ := support (pair i) _ nz
  rw [← hj,slot_pair]
  exact dvd_mul_left _ _

theorem endpoint (p : Plan) (b : Fin 2) (a : Fin (recovery i).prefixSize) :
    state p (change i p v) i.val (2*a.val+b.val) =
      gain i p * change i p v (pair i (b,a)) := by
  rw [atPair,← show (Mask.Weights.order (pair i (b,a))).val.val =
    (2*a.val+b.val)*2^i.val from slot_pair i (b,a),initial_slot]

theorem outside (p : Plan) (a : ℕ) (h : 2*(recovery i).prefixSize ≤ a) :
    state p (change i p v) i.val a = 0 := by
  rw [atPair]
  apply mul_eq_zero_of_right
  by_contra nz
  obtain ⟨j,hj⟩ := support (pair i) _ nz
  rw [slot_pair] at hj
  have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos i.val) hj
  omega

theorem vanishes (eq : Offline.Equations p c) {k : ℕ} (hk : i.val < k) (a : ℕ) :
    state p (change i p v) k a = 0 := by
  induction k, hk using Nat.le_induction generalizing a with
  | base =>
    simp only [state,challenge,dite_eq_left i.isLt,Fin.eta]
    by_cases h : a < (recovery i).prefixSize
    · have step := (change_effect i p v ⟨a,h⟩ (scale_ne eq i.isLt.le) (regular eq i)).2
      dsimp only at step
      rw [← endpoint,← endpoint] at step
      exact step
    · rw [outside i v p _ (by omega),outside i v p _ (by omega)]
      simp
  | succ k _ ih => simp [state,ih]

open Ironwood.Coding

def terminalMap (p : Plan) : Masks →ₗ[F] (Fin 128 → F) :=
  LinearMap.pi fun a => (LinearMap.proj ((index 7).symm a)).comp
    ((LinearMap.proj Fin.elim0).comp (p.terminal.comp scatter))

theorem terminal_at (p : Plan) (a : Fin 128) :
    terminalMap p w a = state p w 13 a.val := by
  have h := finalWord p w Fin.elim0 ((index 7).symm a)
  have z : (index 0 Fin.elim0).val = 0 := by simp
  rw [flat,z,Equiv.apply_symm_apply,pow_zero,mul_one,add_zero] at h
  exact h

theorem terminal_finish (eq : Offline.Equations p c) (t : Fin 128 → F) :
    terminalMap p (finish p t) = t := by
  funext a
  rw [terminal_at,finish_state eq]

theorem terminal_change (eq : Offline.Equations p c) :
    terminalMap p (change i p v) = 0 := by
  funext a
  rw [terminal_at,vanishes i v eq i.isLt]
  rfl

/-- The entire state at each fold depends linearly on the original masks. -/
def layerMap (p : Plan) (k : ℕ) : Masks →ₗ[F] (ℕ → F) where
  toFun w := state p w k
  map_add' x y := by
    induction k with
    | zero => funext a; simp only [state,Pi.add_apply,initial]; split <;> simp
    | succ k ih => funext a; simp only [state,ih,Pi.add_apply]; ring
  map_smul' a x := by
    induction k with
    | zero => funext b; simp only [state,Pi.smul_apply,RingHom.id_apply,initial]; split <;> simp
    | succ k ih => funext b; simp only [state,ih,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem later (eq : Offline.Equations p c) (j : Fin 13) (h : i < j) :
    layerMap p j.val (change i p v) = 0 := funext (vanishes i v eq h)

end Ironwood.Privacy.RS.Query.Fold
