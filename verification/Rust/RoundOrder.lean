import Rust.InnerDraw
import Rust.InnerFrame

/-! The proof arrays run forward while the game numbers the remaining
challenges in descending order. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Driver
open Aeneas Aeneas.Std Result WP epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary Ironwood.Boundary.Channel
open Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Security (Game Digest)
open DriftLab (Messages)

theorem get_nonce {n : ℕ} {v : List U64} {ns : Tagged.Nonces}
    (h : v.map UScalar.val = List.ofFn fun j : Fin n => (ns (n-1-j.val)).toNat)
    {i : ℕ} (lt : i < n) (valid : i < v.length) :
    v[i].val = (ns (n-1-i)).toNat := by
  have eq := congrArg (fun a => a[i]?) h
  simpa [List.getElem?_map,List.getElem?_eq_getElem valid,List.getElem?_ofFn,lt] using eq

theorem advance (ys : List F128) (x : F128) {i : ℕ} (lt : i < ys.length) :
    (ys.set i x).take (i+1) = ys.take i ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  intro j hj hj'
  rw [List.getElem_take]
  by_cases eq : j = i
  · subst j
    rw [List.getElem_set_self]
    simp [List.getElem_append_right, List.length_take,lt.le]
  · have h : j < i := by simp at hj; omega
    rw [List.getElem_set_ne (by omega),List.getElem_append_left (by simp; omega),List.getElem_take]

def flatten {A : Type} : (n : ℕ) → Messages A n → List A
  | 0,_ => []
  | n+1,xs => xs.1 :: flatten n xs.2

theorem flatten_messages {A : Type} (n : ℕ) (xs : Fin n → A) :
    flatten n (Tagged.messages n xs) = List.ofFn xs := by
  induction n with
  | zero => simp [flatten]
  | succ n ih =>
    change xs 0 :: flatten n (Tagged.messages n (Fin.tail xs)) = _
    rw [ih,List.ofFn_succ]
    rfl


open ControlFlow

theorem unroll {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do
      let r ← body x
      match r with
      | .cont x' => loop body x'
      | .done y => ok y) := by
  conv_lhs => unfold loop
  rfl

def ordered (n : ℕ) (xs : Tagged.Values) :=
  List.ofFn fun j : Fin n => xs (n-1-j.val)

theorem ordered_step (n : ℕ) (xs : Tagged.Values) (x : F128) :
    ordered (n+1) (Function.update xs n x) = x :: ordered n xs := by
  rw [ordered,List.ofFn_succ,ordered]
  congr 1
  · simp
  · congr 1
    funext i
    simp only [Fin.val_succ,show n+1-1-(i.val+1) = n-1-i.val by omega,
      Function.update_of_ne (show n-1-i.val ≠ n by omega)]

def points (n : ℕ) (z : Fin n → F128) (xs : Tagged.Values) :=
  List.ofFn fun j : Fin n => (Tagged.step xs (n-1-j.val) (z j)).val

theorem points_step (n : ℕ) (z : Fin (n+1) → F128) (xs : Tagged.Values) (x : F128)
    (ne : x ≠ 1 + z 0) :
    points (n+1) z (Function.update xs n x) = x :: points n (Fin.tail z) xs := by
  rw [points,List.ofFn_succ,points]
  congr 1
  · simp [Tagged.step,ne]
  · congr 1
    funext i
    simp only [Fin.val_succ,show n+1-1-(i.val+1) = n-1-i.val by omega,Tagged.step,
      Function.update_of_ne (show n-1-i.val ≠ n by omega)]
    rfl

end Ironwood.Verifier.Rust.Driver
