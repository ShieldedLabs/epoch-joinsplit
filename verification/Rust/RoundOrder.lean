import Rust.ScalarDraw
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

def gather : ℕ → Tagged.Values → List F128
  | 0,_ => []
  | n+1,v => v n :: gather n v

theorem gather_eq {n : ℕ} {a b : Tagged.Values} (h : ∀ j, j < n → a j = b j) :
    gather n a = gather n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gather,gather,h n (by omega),ih (fun j hj => h j (by omega))]

theorem gather_step (n : ℕ) (v : Tagged.Values) (x : F128) :
    gather (n+1) (Function.update v n x) = x :: gather n v := by
  rw [gather,Function.update_self]
  exact congrArg (x :: ·) (gather_eq fun j h => Function.update_of_ne (by omega) ..)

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

abbrev Series := Digest → List F128 → Game Bool

def Returns {A : Type} (f : Channel.Table) (values : A → List F128) (next : Series)
    (expected : Speculation.RawLog × Bool)
    (r : core.result.Result A epoch_joinsplit.inner.InnerError × Live) : Prop :=
  match r.1 with
  | .Ok v => Valid f r.2 ∧ play f (next (cv r.2) (values v)) r.2 = expected
  | .Err _ => (r.2.history,false) = expected

end Ironwood.Verifier.Rust.Driver
