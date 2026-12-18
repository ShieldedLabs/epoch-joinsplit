module
public import Ironwood.Outer.Opening
public import Ironwood.Outer.Composition
public import Drift.Probability.Proofs.Uniform

/-! One link on two fixed partial words. The next stage owns the entry
query. Sampling and mixing live in its outside family. No leaf is supplied
by the prover in this ideal interface. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Link
open Drift Binary Folding EntryPoint
open scoped Classical

abbrev Mix (y : Opened F I a b j) := Fin (2^13) × (Index y.prior.1 j → F)

/-- Private auxiliary tape for lowering a position query to 64 raw
candidates. Only the tag and injection participate in verification. -/
abbrev Tape := Fin 64 → Fin (2^64)
abbrev Reservation (I : Type) (j : ℕ) := Fin (2^queryBits) × (Fin j ↪ I) × Tape

def reveal {I : Type} {j : ℕ} (c : Reservation I j) : Sample I j := (c.1,c.2.1)

private theorem project_aux (A B C : Type) [Fintype A] [Fintype B] [Fintype C] [Nonempty C] :
    Uniform (fun x : A × B × C => (x.1,x.2.1)) := by
  intro pay
  exact (Uniform.equiv (Equiv.prodAssoc A B C).symm (fun z => pay z.1)).trans
    (Uniform.fst (A := A × B) (B := C) pay)

theorem reveal_uniform {I : Type} [Fintype I] {j : ℕ} :
    Uniform (reveal (I := I) (j := j)) :=
  project_aux (Fin (2^queryBits)) (Fin j ↪ I) Tape

open scoped BigOperators in
theorem reveal_bound {I : Type} [Fintype I] {j : ℕ} (f : Sample I j → ℝ) {p : ℝ}
    (avg : (𝔼 c, f c) ≤ p) : (𝔼 r, f (reveal r)) ≤ p :=
  (reveal_uniform f).le.trans avg

/-- A raw family distinguishes trials even when the same abstract
opening or column follows different earlier messages. Only the
four-byte nonce is serialized. -/
abbrev Trial := Attempt × Wire.ProbeId

def trials : List Trial := (List.finRange (2^32)).map fun i => (i,default)

inductive Query (F I D : Type) (a b : Shape) (j : ℕ) where
  | positions (z : Context F a b) (nonce : Trial)
  | weights (y : Opened F I a b j) (nonce : Trial)
  | other (d : D)

variable {F I K D : Type} {a b : Shape} {j : ℕ} (O : D → Type)

abbrev Result : Query F I D a b j → Type
  | .positions .. => Reservation I j
  | .weights y _ => Mix y
  | .other d => O d

instance [Fintype F] [Fintype I] [∀ d, Fintype (O d)] (k : Query F I D a b j) :
    Fintype (Result O k) := by
  cases k <;> simp only [Result] <;> infer_instance

instance [Nonempty F] [Nonempty (Fin j ↪ I)] [∀ d, Nonempty (O d)]
    (k : Query F I D a b j) : Nonempty (Result O k) := by
  cases k <;> simp only [Result] <;> infer_instance

abbrev Oracle (F I : Type) (a b : Shape) (j : ℕ) :=
  Answer F b (Result (F := F) (I := I) (a := a) (b := b) (j := j) O)

/-- The prover searches the four-byte nonce space. On exhaustion a failed
tag is still checked by the public reduction. -/
def search {Q A : Type} {R : Q → Type} {n : ℕ} [NeZero n]
    (ask : Trial → Algo R (Fin n × A)) : List Trial → Algo R Trial
  | [] => (ask default).bind fun _ => .done default
  | i :: is => (ask i).bind fun c => if c.1 = 0 then .done i else search ask is

variable [Field F] [Fintype F] [Fintype I] [Fintype K] (L : Link F I K a b j)

def source : Boundary (Oracle O F I a b j) := pinnedBoundary (s := a) L.old 0

def priorCredit (x : State F a 0) (_ : Pin F b) (w : Option (Table F a.m a.depth)) :=
  if ∃ t, w = some t ∧ x.pinned L.old t then (1:ℝ) else x.best L.old

def pinNext := pin (Result O) L.bad (L.source O) L.priorCredit L.layout

def passes (y : Opened F I a b j) (t : Table F b.m b.depth) :=
  y.prior.2.agrees L.next t ∧ L.validOpen y ∧
    Disclosure.passes L.old y.prior.1 (L.layout.symm t) y.sample.2

def opened : Boundary (Oracle O F I a b j) where
  Public := Opened F I a b j
  Private := Table F b.m b.depth
  Witness := Table F b.m b.depth
  potential _ y w := if L.bad y.prior.2.points then 1 else
    if ∃ t, w = some t ∧ L.passes y t then 1 else 0

/-- Extraction reverses the layout and decodes only the previous word. -/
def sample : Reduction (marked (Result O) L.bad (L.source O) L.priorCredit)
    (L.opened O) Trial where
  reduce z i := .query (.outside (.positions z i)) fun c => .done ⟨z,i.1,reveal c⟩
  prove z t := (search (fun i => Algo.query (O := Oracle O F I a b j)
    (.outside (.positions z i)) .done) trials).bind fun i => .done (i,t)
  extract _ z _ t := recover L.old L.decode z.1 (L.layout.symm t)

/-- Encode rejection by an unsatisfiable linear claim, since Drift reductions
are total. No extra equation or message is sent on the successful path. -/
def claim (y : Opened F I a b j) (c : Mix y) : Binary.Sum F b.m b.depth :=
  if L.validOpen y ∧ c.1 = 0 then ((L.batch y).mix c.2).claim else ⟨0,0,1⟩

def mix : Reduction (L.opened O) (ready L.next (Result O) L.bad) Trial where
  reduce y i := .query (.outside (.weights y i)) fun c => .done (L.claim y c,y.prior.2)
  prove y t := (search (fun i => Algo.query (O := Oracle O F I a b j)
    (.outside (.weights y i)) .done) trials).bind fun i => .done (i,t)
  extract _ _ _ := some

def reduce :=
  (L.pinNext O).compose ((L.sample O).compose ((L.mix O).compose
    (EntryPoint.attach L.next (Result O) L.bad)))

end Ironwood.Outer.Link
