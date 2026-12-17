import Ironwood.Privacy.Simulation.Inner
import Boundary.RSSeparation

/-! Place the active packed witness, all pad coordinates and the three
bridge helpers in one word. The public address checks are independent
of both the witness and the challenges. -/
noncomputable section
namespace Ironwood.Privacy.Bridge
open Ironwood.Inner Ironwood.Composition DriftLab
open scoped Classical

private def atIndex {A : Type} : (n : ℕ) → Messages A n → Fin n → A
  | 0, _, i => i.elim0
  | n+1, (x,xs), i => Fin.cases x (atIndex n xs) i

private theorem gathered {A B : Type} (f : A → B) (n : ℕ) (x : Messages A n) (y : Messages B n)
    (ok : ∀ i, f (atIndex n x i) = atIndex n y i) : gather f n x = y := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    obtain ⟨x,xs⟩ := x
    obtain ⟨y,ys⟩ := y
    exact Prod.ext (ok 0) (ih xs ys (fun i => ok i.succ))

inductive Part (L : Layout)
  | word (i : Fin N) (active : (L.privateAt i).isSome)
  | skip (i : Fin 63)
  | round (i : Fin 21) (slope : Bool)
  | a | b
  | frob (i : Fin 7)
  | r | s | c

variable {L : Layout}

def Part.slot : Part L → Slot
  | .word i h => (L.privateAt i).get h
  | .skip i => L.pads.skip i
  | .round i false => (atIndex 21 L.pads.rounds i).1
  | .round i true => (atIndex 21 L.pads.rounds i).2
  | .a => L.pads.a
  | .b => L.pads.b
  | .frob i => atIndex 7 L.pads.frob i
  | .r => L.r
  | .s => L.s
  | .c => L.c

def Part.value (w : Packed) (p : Seeds) : Part L → GF128
  | .word i _ => w i
  | .skip i => p.1.skip i
  | .round i false => (atIndex 21 p.1.rounds i).1
  | .round i true => (atIndex 21 p.1.rounds i).2
  | .a => p.1.a
  | .b => p.1.b
  | .frob i => atIndex 7 p.1.frob i
  | .r => p.2.1
  | .s => p.2.2
  | .c => p.2.1^2 + p.2.2*p.1.b

structure Distinct (profile : Mask.Profile) (L : Layout) : Prop where
  unique : Function.Injective (Part.slot (L := L))
  free : ∀ j : Part L, Available profile j.slot

def place (L : Layout) (w : Packed) (p : Seeds) : Word := fun i j =>
  Function.extend (Part.slot (L := L)) (Part.value w p) 0 (i,j)

variable {profile : Mask.Profile}

theorem placed_at (ok : Distinct profile L) (w : Packed) (p : Seeds) (j : Part L) :
    get (place L w p) j.slot = j.value w p :=
  ok.unique.extend_apply _ _ j

private theorem pads (x : Word) (p : Pads)
    (skip : ∀ i, get x (L.pads.skip i) = p.skip i)
    (rounds : ∀ i, Prod.map (get x) (get x) (atIndex 21 L.pads.rounds i) = atIndex 21 p.rounds i)
    (a : get x L.pads.a = p.a) (b : get x L.pads.b = p.b)
    (frob : ∀ i, get x (atIndex 7 L.pads.frob i) = atIndex 7 p.frob i) :
    L.readPads x = p := by
  have h := gathered (Prod.map (get x) (get x)) 21 L.pads.rounds p.rounds rounds
  have k := gathered (get x) 7 L.pads.frob p.frob frob
  simp only [Layout.readPads,h,k,a,b,funext skip]

private theorem at_gather {A B : Type} (f : A → B) (n : ℕ) (x : Messages A n) (i : Fin n) :
    atIndex n (gather f n x) i = f (atIndex n x i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨x,xs⟩ := x
    exact Fin.cases rfl (fun j => ih xs j) i

theorem Distinct.separated (ok : Distinct profile L) : Separated profile L := by
  refine ⟨?_,?_,ok.free .r,ok.free .s,ok.free .c⟩
  · intro i j h
    have active : (L.privateAt i).isSome := by simp [h]
    have eq : (Part.word (L := L) i active).slot = j := by simp [Part.slot,h]
    exact eq ▸ ok.free (.word i active)
  · intro x y eq
    apply pads x (L.readPads y) (fun i => eq _ (ok.free (.skip i))) _
      (eq _ (ok.free .a)) (eq _ (ok.free .b))
    · intro i
      simp only [Layout.readPads,at_gather]
      exact eq _ (ok.free (.frob i))
    · intro i
      simp only [Layout.readPads,at_gather]
      exact Prod.ext (eq _ (ok.free (.round i false))) (eq _ (ok.free (.round i true)))

def Supported (L : Layout) (w : Packed) :=
  ∀ i : Fin N, 13 ≤ i.val → L.privateAt i = none → w i = 0

variable {I : Circuit} {x : Binary.Bits (N*128)}

private theorem public_word (pub : Layout.Public I) (h : R1CS.publicHolds I () x)
    (i : Fin N) (small : i.val < 13) :
    Frobenius.pack gf128TraceBasis (I.publicBits ()) i = Frobenius.pack gf128TraceBasis x i := by
  unfold Frobenius.pack
  apply Finset.sum_congr rfl
  intro j _
  have le : finProdFinEquiv (i,j) ≤ I.lastPublic := by
    change j.val + 128*i.val ≤ I.lastPublic.val
    have := pub.length
    omega
  rw [h.2 _ le]

theorem Distinct.placed (ok : Distinct profile L) (pub : Layout.Public I)
    (valid : R1CS.statement I (fun _ => x) () x)
    (supp : Supported L (Frobenius.pack gf128TraceBasis x)) (k : InnerTape) :
    Placed L I (k.proof I x).2 (place L (Frobenius.pack gf128TraceBasis x)) := by
  rw [k.packed I x valid]
  let w := Frobenius.pack gf128TraceBasis x
  refine ⟨?_,?_,fun p => placed_at ok w p .r,fun p => placed_at ok w p .s,
    fun p => placed_at ok w p .c⟩
  · intro p
    change Layout.restore L.privateAt I (place L w p) = w
    funext i
    unfold Layout.restore
    split
    · exact public_word pub valid.1.2 i (by assumption)
    · rename_i h
      cases e : L.privateAt i with
      | none => exact (supp i (Nat.le_of_not_lt h) e).symm
      | some j =>
        have active : (L.privateAt i).isSome := by simp [e]
        have atSlot := placed_at ok w p (.word i active)
        change Composition.get (place L w p) j = w i
        simpa only [Part.slot,e,Option.get_some,Part.value] using atSlot
  · intro p
    exact pads (L := L) (place L w p) p.1 (fun i => placed_at ok w p (.skip i))
      (fun i => Prod.ext (placed_at ok w p (.round i false)) (placed_at ok w p (.round i true)))
      (placed_at ok w p .a) (placed_at ok w p .b) (fun i => placed_at ok w p (.frob i))

end Ironwood.Privacy.Bridge
