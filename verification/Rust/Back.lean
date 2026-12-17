import Rust.Echelon
import Rust.Accumulator

/-! In back substitution the machine word stores exactly the unique
suffix satisfying the already processed equations. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Gauss
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.terminal
set_option maxHeartbeats 1200000

variable {n : ℕ}

def augment (u : Fin n → F128) : Fin (n+1) → F128 := Fin.snoc u 1

def products (x y : List F128) := List.zipWith (· * ·) x y

theorem augmented {v : Line} (len : v.val.length = n+1) (u : Fin n → F128) :
    eval (coeff v) (augment u) =
      (products (v.val.take n) (List.ofFn u)).sum + v.val[n] := by
  rw [eval,Fin.sum_univ_castSucc,← List.sum_ofFn]
  have last : coeff v (Fin.last n) = v.val[n] := by simp [coeff,len]
  rw [last,augment,Fin.snoc_last,mul_one]
  congr 2
  apply List.ext_getElem
  · simp [products,len]
  · intro k h g
    simp [products,coeff,List.getElem_zipWith,len]

private theorem equation {k : ℕ} (lt : k < n) {v : Line} (lead : Leading n k v)
    (u : Fin n → F128) :
    eval (coeff v) (augment u) = 0 ↔
      u ⟨k,lt⟩ = v.val[n]'(by rw [lead.1.1]; omega) +
        (products ((v.val.take n).drop (k+1)) ((List.ofFn u).drop (k+1))).sum := by
  have len := lead.1.1
  let xs := products (v.val.take n) (List.ofFn u)
  have size : xs.length = n := by simp [xs,products,len]
  have vanish : (xs.take k).sum = 0 := by
    apply List.sum_eq_zero
    intro t mem
    obtain ⟨l,hl,rfl⟩ := List.getElem_of_mem mem
    have small : l < k := by simp [size] at hl; omega
    have zero := lead.1.2 ⟨l,by omega⟩ small
    simp [coeff,len,show l < n+1 by omega] at zero
    simp [xs,products,List.getElem_zipWith,zero]
  have main : xs[k]'(by omega) = u ⟨k,lt⟩ := by
    have one := lead.2 ⟨k,by omega⟩ rfl
    simp [coeff,len,show k < n+1 by omega] at one
    simp [xs,products,List.getElem_zipWith,one]
  have split : xs.sum = u ⟨k,lt⟩ + (xs.drop (k+1)).sum := by
    calc
      _ = (xs.take k ++ xs.drop k).sum := by rw [List.take_append_drop]
      _ = _ := by rw [List.sum_append,vanish,zero_add,List.drop_eq_getElem_cons
        (show k < xs.length by omega),List.sum_cons,main]
  rw [augmented len,split,add_assoc,CharTwo.add_eq_zero,add_comm _ v.val[n]]
  simp only [xs,products,List.drop_zipWith]

private def Suffix (n : ℕ) (sys : List Line) (word : List F128) (i : ℕ) :=
  ∀ u : Fin n → F128, solves (sys.drop i) (augment u) ↔
    (List.ofFn u).drop i = word.drop i

private theorem extend {k : ℕ} (lt : k < n) {sys : List Line} (hk : k < sys.length)
    {word : List F128} (size : word.length = n) (lead : Leading n k sys[k])
    (s : Suffix n sys word (k+1)) {y : F128}
    (value : y = sys[k].val[n]'(by rw [lead.1.1]; omega) +
      (products ((sys[k].val.take n).drop (k+1)) (word.drop (k+1))).sum) :
    Suffix n sys (word.set k y) k := by
  intro u
  rw [List.drop_eq_getElem_cons hk,cons,s,equation lt lead,List.drop_eq_getElem_cons
    (show k < (List.ofFn u).length by simpa),List.drop_eq_getElem_cons
    (show k < (word.set k y).length by simpa [size]),List.getElem_set_self,
    List.drop_set_of_lt (Nat.lt_succ_self k),List.cons.injEq,List.getElem_ofFn,value]
  apply and_congr_left
  intro eq
  rw [eq]

theorem back {m : Usize} {a : Matrix} (upper : Upper m.val a)
    (system : alloc.vec.Vec Line) (data : system.val = a.val)
    (word : Line) (width : word.val.length = m.val) :
    reconstruct_loop1 m system word m ⦃ out =>
      out.val.length = m.val ∧ ∀ u : Fin m.val → F128,
        solves a.val (augment u) ↔ List.ofFn u = out.val ⦄ := by
  have size := congrArg List.length data |>.trans upper.1
  unfold reconstruct_loop1
  apply loop.spec_decr_nat (fun q => q.2.val)
    (fun q => q.2.val ≤ m.val ∧ q.1.val.length = m.val ∧ Suffix m.val system.val q.1.val q.2.val)
  · rintro ⟨w,i⟩ ⟨le,len,s⟩
    dsimp only at *
    simp only [reconstruct_loop1.body]
    split
    · have pos : 0 < i.val := by scalar_tac
      step as ⟨k,sub⟩
      have lt : k.val < m.val := by omega
      have hi : k.val < system.val.length := by omega
      have lead : Leading m.val k.val system.val[k.val] := by
        simp only [data]
        exact upper.2 _ _
      step as ⟨v,hv⟩
      have width : v.val.length = m.val + 1 := hv.symm ▸ lead.1.1
      step as ⟨rhs,hr⟩
      step as ⟨t,inc⟩
      step as ⟨x,hx,_⟩
      step as ⟨z,hz,_⟩
      have xs : x.val = (v.val.take m.val).drop (k.val+1) := by
        rw [hx,inc,List.slice,List.drop_take]
      have zs : z.val = w.val.drop (k.val+1) := by rw [hz,inc]
      apply spec_bind (Native.dot_eq x z (by simp [xs,zs,width,len]))
      intro f dot
      rw [Native.xor_eq,bind_ok]
      step as ⟨_,set,_,hset⟩
      refine ⟨lt.le,by simp [hset,len],?_,by omega⟩
      rw [hset,alloc.vec.Vec.set_val_eq]
      rw [show i.val = k.val+1 by omega] at s
      apply extend lt hi len lead s
      simp only [hr,dot,xs,zs,products,hv]
    · have endAt : i.val = 0 := by scalar_tac
      apply (spec_ok _).mpr
      refine ⟨len,?_⟩
      simpa only [Suffix,endAt,data,List.drop_zero] using s
  · refine ⟨le_rfl,width,?_⟩
    intro u
    simp [List.drop_eq_nil_of_le (show system.val.length ≤ m.val by omega),
      List.drop_eq_nil_of_le (show word.val.length ≤ m.val by omega),solves]

end Ironwood.Verifier.Rust.Gauss
