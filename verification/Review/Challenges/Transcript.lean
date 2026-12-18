import Review.Challenges.Fields

/-! A successful structured transcript records each call and answer in
order. It can be checked without an oracle table, just as the independent
challenge experiment can answer each call without a lookup. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Inner Binary Folding
open Privacy.RS Privacy.RS.Concrete Privacy.RS.Query
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

section
variable {Q A B I : Type} {O : Q → Type} {m : ℕ} [NeZero m]

inductive Trace : Algo O A → Log O → A → Prop
  | done (x : A) : Trace (.done x) [] x
  | ask (i : Q) (f : O i → Algo O A) (y : O i) {l x} :
      Trace (f y) l x → Trace (.query i f) (⟨i,y⟩ :: l) x

theorem Trace.chain {p : Algo O A} {l : Log O} {a : A}
    (first : Trace p l a) (f : A → Algo O B) {r : Log O} {b : B}
    (next : Trace (f a) r b) : Trace (p.bind f) (l ++ r) b := by
  induction first with
  | done => exact next
  | ask i g y _ ih => exact .ask i _ y (ih next)

theorem Trace.bind {p : Check O A} {l : Log O} {a : A}
    (first : Trace p.run l (some a)) (f : A → Check O B) {r : Log O} {b : B}
    (next : Trace (f a).run r (some b)) :
    Trace (p >>= f).run (l ++ r) (some b) := by
  exact first.chain (fun y => match y with
    | none => .done none
    | some z => (f z).run) next

theorem Trace.finish {p : Check O A} {l : Log O} {a : A}
    (first : Trace p.run l (some a)) (f : A → B) :
    Trace (p >>= fun x => pure (f x)).run l (some (f a)) := by
  simpa only [List.append_nil] using
    first.bind (fun x => pure (f x)) (r := []) (b := f a) (.done _)

/-- Keep failed answers intact and leave the winner's payload open. -/
structure SearchTape (I : Type) (m : ℕ) (A : Type) where
  failed : List (I × Fin m × A)
  winner : I

namespace SearchTape

def Valid (u : SearchTape I m A) (ids : List I) :=
  (u.failed.map Prod.fst ++ [u.winner]) <+: ids ∧ ∀ z ∈ u.failed, z.2.1 ≠ 0

variable (key : I → Q) (decode : ∀ i, O (key i) ≃ Fin m × A)

def log (u : SearchTape I m A) (a : A) : Log O :=
  (u.failed ++ [(u.winner,0,a)]).map fun z : I × Fin m × A => ⟨key z.1,(decode z.1).symm z.2⟩

theorem trace (u : SearchTape I m A) (a : A) {ids : List I} (ok : u.Valid ids) :
    Trace (Search.find key decode ids).run (u.log key decode a) (some (u.winner,a)) := by
  rcases u with ⟨f,j⟩
  obtain ⟨⟨tail,rfl⟩,miss⟩ := ok
  simp only [log,List.append_assoc,List.singleton_append]
  induction f with
  | nil =>
    refine .ask _ _ ((decode j).symm (0,a)) ?_
    simp only [Equiv.apply_symm_apply,ite_true]
    exact .done _
  | cons z f ih =>
    refine .ask _ _ ((decode z.1).symm z.2) ?_
    dsimp only
    rw [Equiv.apply_symm_apply,ite_eq_right (miss z List.mem_cons_self)]
    exact ih fun t mem => miss _ (List.mem_cons_of_mem _ mem)

end SearchTape
end

variable {s : Schedule} {D : Type} (O : D → Type)

abbrev Attempts (s : Schedule) := ∀ i : Fin s.shape.depth,
  SearchTape (Nonce s.shape) (2^s.shape.workBits) (F × Weights F i.val (s.shape.fresh i.val))

structure Transcript (O : D → Type) (s : Schedule) (n : ℕ) where
  message : Wire.Rounds F s.shape n
  exit : State F s.shape 0
  mix : Fin exit.count → F
  log : Log (Outer.Answer F s.shape O)

variable (a : Stage s) (d : Disclosure s) (u : Attempts s)

/-- Reconstruct all public fields and the full structured history using
only the disclosure, challenge plan and work attempts. -/
def play : (n : ℕ) → n ≤ s.shape.depth → (x : State F s.shape n) →
    (Fin x.count → F) → Transcript O s n
  | 0, _, x, v => ⟨(),x,v,[]⟩
  | n+1, h, x, _ =>
    let i : Fin s.shape.depth := ⟨n,h⟩
    let g := header (d.2.2 i)
    let p := a.c.fresh i
    let e := (d.2.2 i).2.2
    let z := (a.c.r i,pack (a.r.fresh i) n)
    let l := (u i).log (Sender.closeKey (D := D) x g.packet p e)
      (O := Outer.Answer F s.shape O) (fun _ => Equiv.refl _) z
    let y := advance x g.packet p e (0,z)
    let rest := play n i.isLt.le y (a.r.fresh i)
    ⟨(⟨⟨g,e,(u i).winner⟩,default⟩,rest.message),rest.exit,rest.mix,
      ⟨.probes x g.packet default,p⟩ :: (l ++ rest.log)⟩

/-- The exit equation is determined before checking the search tapes. -/
theorem exitAligned (n : ℕ) (h : n ≤ s.shape.depth) (x : State F s.shape n)
    (v : Fin x.count → F) (ok : Aligned a h x v) :
    let out := play O a d u n h x v
    Aligned a (Nat.zero_le _) out.exit out.mix := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    rw [play]
    exact ih _ _ _ (ok.advance _ _)

theorem reconstruct (ids : List (Nonce s.shape)) (valid : ∀ i, (u i).Valid ids)
    (w : Composition.Word) (n : ℕ) (h : n ≤ s.shape.depth) (x : State F s.shape n)
    (v : Fin x.count → F) (ok : Aligned a h x v) :
    let out := play O a (disclose a.c a.t w) u n h x v
    Trace (Sender.rounds O ids n x (atDepth a.t a.c.r n h w)).run out.log
      (some ⟨out.message,out.exit,Running.out a.c a.t w⟩) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    let i : Fin s.shape.depth := ⟨n,h⟩
    let d := disclose a.c a.t w
    let g := header (d.2.2 i)
    let p := a.c.fresh i
    let e := (d.2.2 i).2.2
    let z := (a.c.r i,pack (a.r.fresh i) n)
    let y := advance x g.packet p e (0,z)
    have next := ih i.isLt.le y (a.r.fresh i) (ok.advance g.packet e)
    rw [Sender.rounds,ok.header]
    refine Trace.ask (O := Outer.Answer F s.shape O) (Outer.Key.probes (D := D) x g.packet default) _ p ?_
    have work : Trace (Sender.work O ids x g.packet p e).run _ (some ((u i).winner,z)) :=
      SearchTape.trace (Sender.closeKey x g.packet p e) (O := Outer.Answer F s.shape O) (fun _ => Equiv.refl _) _ z (valid i)
    rw [a.down i] at next
    refine work.bind _ ?_
    exact next.finish (fun r : Sender.Result s.shape n =>
      (⟨(⟨⟨g,e,(u i).winner⟩,default⟩,r.message),r.exit,r.column⟩ : Sender.Result s.shape (n+1)))

end Review.Fields
