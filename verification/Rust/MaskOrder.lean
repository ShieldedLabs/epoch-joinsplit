import Rust.MaskIterator

/-! A strided group visits only marked positions. Since the visit order
is strictly increasing and the cardinality agrees, it realizes the
unique increasing enumeration used by the weight draw. -/
noncomputable section
namespace Ironwood.Verifier.Rust.MaskRuns
open Ironwood.Privacy.Mask
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

private theorem dense (k x : ℕ) (size : k < 13) (lt : x < 2 * Privacy.Mask.count k) :
    marked (k+1) x := by
  induction k generalizing x with
  | zero =>
    by_cases odd : x%2 = 1
    · rw [show x = 2*(x/2)+1 by omega,odd_slot]; omega
    rw [show x = 2*(x/2) by omega,even_slot]
    rfl
  | succ k ih =>
    by_cases odd : x%2 = 1
    · rw [show x = 2*(x/2)+1 by omega,odd_slot]; omega
    rw [show x = 2*(x/2) by omega,even_slot]
    have le : Privacy.Mask.count (k+1) ≤ 2 * Privacy.Mask.count k :=
      (show ∀ i : Fin 12, Privacy.Mask.count (i.val+1) ≤ 2 * Privacy.Mask.count i.val by
        decide +kernel) ⟨k,by omega⟩
    exact ih _ (by omega) (by omega)

private theorem shift {k x} (h : marked k x) (j : ℕ) : marked (k+j) (2^j*x) := by
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ',Nat.mul_assoc,Nat.add_succ,even_slot]; exact ih

private theorem member {b j x : ℕ} (d : j ≤ 13)
    (limit : j = 13 ∨ b ≤ boundary (j+1)) (lt : 2^j * x < b) :
    marked 13 (2^j * x) := by
  suffices marked (13-j) x by
    simpa only [Nat.sub_add_cancel d] using shift this j
  rcases limit with eq|le
  · subst j; rfl
  by_cases last : j = 13
  · subst j; rfl
  rw [show 13-j = 12-j+1 by omega]
  apply dense _ _ (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 2^j)
  rw [← Nat.mul_assoc,← pow_succ,Nat.mul_comm (2^(j+1))]
  exact lt_of_lt_of_le lt le

private def check : ℕ → Runs → ℕ → Bool
  | _, [], t => decide (t = 0)
  | a, (b,j)::rs, t =>
    let n := (b-a) / 2^j
    decide (j ≤ 13 ∧ b ≤ 2^20 ∧ (j = 13 ∨ b ≤ boundary (j+1)) ∧
      2^j ∣ a ∧ 0 < n ∧ a + 2^j*n = b ∧ n ≤ t) && check b rs (t-n)

private theorem sound {a rs t} (ok : check a rs t) :
    ∃ xs, Walk a rs xs ∧ xs.length = t ∧ xs.Pairwise (· < ·) ∧
      ∀ x ∈ xs, a ≤ x ∧ x < 2^20 ∧ marked 13 x := by
  induction rs generalizing a t with
  | nil => exact ⟨[],.nil _,by simpa [check] using ok.symm,by simp,by simp⟩
  | cons r rs ih =>
    obtain ⟨b,j⟩ := r
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨depth,fit,limit,dvd,pos,stop,space⟩,rest⟩ := ok
    obtain ⟨ys,walk,len,sorted,valid⟩ := ih rest
    generalize (b-a)/2^j = n at *
    cases n with
    | zero => omega
    | succ n =>
      have bounds : ∀ x ∈ List.range' a (n+1) (2^j), a ≤ x ∧ x < b ∧ marked 13 x := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hx
        have lt : a + 2^j*i < b := by
          rw [← stop]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hi (by positivity)) _
        refine ⟨by omega,lt,?_⟩
        obtain ⟨m,hm⟩ := dvd
        rw [hm,← Nat.mul_add] at lt ⊢
        exact member depth limit lt
      refine ⟨_,.run (by omega) fit stop walk,by simp only [List.length_append,List.length_range']; omega,?_,?_⟩
      · exact List.pairwise_append.mpr ⟨List.pairwise_lt_range' _ (by positivity),sorted,
          fun x hx y hy => lt_of_lt_of_le (bounds x hx).2.1 (valid y hy).1⟩
      intro x hx
      rcases List.mem_append.mp hx with left|right
      · obtain ⟨lo,hi,m⟩ := bounds x left
        exact ⟨lo,lt_of_lt_of_le hi fit,m⟩
      · obtain ⟨lo,hi,m⟩ := valid x right
        exact ⟨by omega,hi,m⟩

def schedule := segments 13 ++ [(2^20,13)]

def addresses := List.ofFn fun i : Fin 2248 => (Weights.order i).val.val

theorem ordered : Walk 0 schedule addresses := by
  obtain ⟨xs,w,len,sorted,valid⟩ := sound (show check 0 schedule 2248 by decide +kernel)
  let idx (i : Fin 2248) : Fin xs.length := i.cast len.symm
  let entry (i : Fin 2248) := xs.get (idx i)
  have spec (i : Fin 2248) : entry i < 128*2^13 ∧ marked 13 (entry i) :=
    (valid _ (List.get_mem xs (idx i))).2
  let f (i : Fin 2248) : Positions 13 := ⟨⟨entry i,(spec i).1⟩,(spec i).2⟩
  have mono : StrictMono f := fun i j lt =>
    List.pairwise_iff_get.mp sorted (idx i) (idx j) lt
  have eq : Weights.order.symm ∘ f = id :=
    (Weights.order.symm.strictMono.comp mono).eq_id
  have atPos (i : Fin 2248) : f i = Weights.order i :=
    Weights.order.symm.injective ((congrFun eq i).trans (Weights.order.symm_apply_apply i).symm)
  suffices xs = addresses from this ▸ w
  unfold addresses
  apply List.ext_get (by rw [List.length_ofFn,len])
  intro i h _
  rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_ofFn]
  exact congrArg (fun x : Positions 13 => x.val.val) (atPos ⟨i,by omega⟩)

end Ironwood.Verifier.Rust.MaskRuns
