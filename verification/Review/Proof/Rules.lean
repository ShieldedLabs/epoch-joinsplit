import Review.Cost

noncomputable section
namespace Review.Cost
open Ironwood
variable {X A B I : Type} {l : X → Commitment.History} {g t : Bank X}
    {f : X → A} {h : X → B} {n m k : ℕ}

theorem more (a : Cost l g f n) (inc : g ⊆ t) : Cost l t f n := by
  induction a generalizing t with
  | input mem => exact input (inc mem)
  | fixed a => exact fixed a
  | pad _ p ih => exact pad (ih inc) p
  | save _ _ ia ib => exact save (ia inc) (ib (Set.insert_subset_insert inc))
  | pair _ _ ia ib => exact pair (ia inc) (ib inc)
  | fst _ ih => exact fst (ih inc)
  | snd _ ih => exact snd (ih inc)
  | tab _ ih => exact tab fun i => ih i inc
  | atIdx i _ ih => exact atIdx i (ih inc)
  | mux s _ _ _ ip ia ib => exact mux s (ip inc) (ia inc) (ib inc)
  | and _ _ ia ib => exact and (ia inc) (ib inc)
  | neg _ ih => exact neg (ih inc)
  | fma _ _ _ ia ib ic => exact fma (ia inc) (ib inc) (ic inc)
  | eq _ _ ia ib => exact eq (ia inc) (ib inc)
  | unpush _ ih => exact unpush (ih inc)
  | inv _ ih => exact inv (ih inc)
  | coeff i _ ih => exact coeff i (ih inc)
  | array size _ ih => exact array size (fun i h => ih i h inc)
  | succ _ ok ih => exact succ (ih inc) ok
  | le _ _ ok ia ib => exact le (ia inc) (ib inc) ok
  | lookup _ ih => exact lookup (ih inc)
  | pack _ ih => exact pack (ih inc)
  | bit i _ ih => exact bit i (ih inc)
  | wordEq _ _ ia ib => exact wordEq (ia inc) (ib inc)

theorem use (a : Cost l g f n)
    (rest : ∀ t : Bank X, g ⊆ t → Cost l t f 0 → Cost l t h m) :
    Cost l g h (n+m) :=
  a.save (rest _ (Set.subset_insert ..) (.input (Set.mem_insert ..)))

theorem gather [Fintype I] {a : X → I → A}
    (p : ∀ i, Cost l g (fun x => a x i) n) (bound : Fintype.card I * n ≤ m) :
    Cost l g a m := (tab p).pad bound

theorem rewrite {f' : X → A} (a : Cost l g f n) (e : ∀ x, f x = f' x) :
    Cost l g f' n := (funext e : f = f') ▸ a

theorem choose {p : X → Prop} {u v : X → A} [DecidablePred p] (hp : Cost l g p k)
    (hu : Cost l g u n) (hv : Cost l g v m) (s : Scalar A) :
    Cost l g (fun x => if p x then u x else v x) (k+n+m+1) :=
  (mux s hp hu hv).rewrite fun x => by split <;> simp_all only

theorem plus {a b : X → F} (ha : Cost l g a n) (hb : Cost l g b m) :
    Cost l g (fun x => a x + b x) (n+m+1) :=
  (ha.fma (.fixed 1) hb).rewrite fun x => by simp

theorem sub {a b : X → F} (ha : Cost l g a n) (hb : Cost l g b m) :
    Cost l g (fun x => a x - b x) (n+m+1) :=
  (ha.plus hb).rewrite fun _ => (CharTwo.sub_eq_add _ _).symm

theorem mul {a b : X → F} (ha : Cost l g a n) (hb : Cost l g b m) :
    Cost l g (fun x => a x * b x) (n+m+1) :=
  (ha.fma hb (.fixed 0)).rewrite fun x => by simp

end Review.Cost
