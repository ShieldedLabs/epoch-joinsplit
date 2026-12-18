import Review.Commitment.LeafEntropy
import Review.Rank.Availability

/-! A named root can be reached either through a fresh compression
reply hitting an old input or by using old blocks all the way down
the left spine. The prior cache need not be collision free. -/
noncomputable section
namespace Review.Root
open Drift Binary Ironwood Boundary OuterProof Commitment Finset Privacy.RS
open Privacy.RS.Concrete (scatter S₁)
open FiatShamir.Blake3 (Digest Block Answer)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 550000

attribute [local irreducible] Finset.expect

variable (h : Online.Log)
def pool := ((Online.raw h).map fun e => e.input.2.1).toFinset

private def roots := h.filterMap fun e => (branch e.input.1).map (·.root)

def known := ((roots h) ++ (Online.raw h).map (fun e => e.input.1) ++
  (Online.raw h).map (fun e => e.input.2.1.1)).toFinset

private theorem length : (Online.raw h).length ≤ h.length := List.length_filterMap_le _ _

theorem poolSize : (pool h).card ≤ h.length :=
  (List.toFinset_card_le _).trans (by rw [List.length_map]; exact length h)

theorem knownSize : (known h).card ≤ 3*h.length := by
  refine (List.toFinset_card_le _).trans ?_
  have root : (roots h).length ≤ h.length := List.length_filterMap_le _ _
  simp only [List.length_append,List.length_map]
  have := length h
  omega

theorem fresh (a : Online.Stamp) (outside : a.root ∉ known h) : Fresh h a := by
  intro e mem eq
  apply outside
  apply List.mem_toFinset.mpr
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_filterMap.mpr ⟨e,mem,by rw [eq]; rfl⟩))

def Old (r : History) := ∀ e ∈ r, e.output.1 ∈ known h → e ∈ Online.raw h

variable {r : History} (old : Old h r)
include old

private theorem peel {k : Key} {d : Digest} (hit : d ∈ known h)
    (run : (compress k).replay r = some d) :
    k.1 ∈ known h ∧ k.2.1.1 ∈ known h ∧ k.2.1 ∈ pool h := by
  simp only [compress,Algo.replay,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨y,found,rfl⟩ := run
  have mem := old _ (Log.mem_of_lookup found) hit
  refine ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ ?_)),
    List.mem_toFinset.mpr (List.mem_append_right _ ?_),List.mem_toFinset.mpr ?_⟩
  all_goals exact List.mem_map.mpr ⟨_,mem,rfl⟩

private theorem leaf (iv : Digest) (c : BitVec 64) (n : ℕ) (last : Bool)
    (b : Fin n → Block) (d : Digest) (hit : d ∈ known h)
    (run : (Blocks.hash Leaf.flags iv c n last b).replay r = some d) :
    ∀ i, b i ∈ pool h := by
  induction n generalizing d last with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [Blocks.hash,Algo.replay_bind,Option.bind_eq_some_iff] at run
    obtain ⟨cv,prev,step⟩ := run
    obtain ⟨earlier,_,here⟩ := peel h old hit step
    intro i
    refine Fin.lastCases (motive := fun i => b i ∈ pool h) here (fun j => ?_) i
    exact ih false (Fin.init b) cv earlier prev j

private theorem left (f : ℕ → Algo Answer Digest) (n : ℕ) (t : OuterProof.Tree n)
    (hit : t.digest ∈ known h) (run : (Tree.build LaneCodec.iv f n 0).replay r = some t) :
    ∃ d ∈ known h, (f 0).replay r = some d := by
  induction n with
  | zero =>
    simp only [Tree.build,Algo.replay_bind,Option.bind_eq_some_iff,Algo.replay,Option.some.injEq] at run
    obtain ⟨d,ok,rfl⟩ := run
    exact ⟨d,hit,ok⟩
  | succ n ih =>
    simp only [Tree.build,Algo.replay_bind,Option.bind_eq_some_iff,Algo.replay,Option.some.injEq] at run
    obtain ⟨l,first,_,_,d,step,rfl⟩ := run
    exact ih l (peel h old hit step).2.1 first

def hash (w : Composition.Word) (i : ℕ) :=
  LaneCodec.first.hash i (if h : i < S₁.positions then encoded S₁ w ⟨i,h⟩ else 0)

def build (w : Composition.Word) := Tree.build LaneCodec.iv (hash w) 20 0

theorem guessed (w : Composition.Word) (t : FirstTree) (hit : t.digest ∈ known h)
    (run : (build w).replay r = some t) : ∀ i, blocks w ⟨0,by decide⟩ i ∈ pool h := by
  obtain ⟨d,mem,hashed⟩ := left h old (hash w) 20 t hit run
  rw [hash,dite_eq_left (by decide)] at hashed
  exact leaf h old LaneCodec.iv (LaneCodec.first.counter 0) 4 true (blocks w ⟨0,by decide⟩) d mem hashed

omit old in
theorem cost (w : Composition.Word) : Reference.maxCalls (build w) ≤ 2^23 := by
  refine (Forest.buildBound (hash w) 20 0 4 ?_).trans (by decide)
  intro j
  unfold hash Commitment.Layout.hash
  exact Forest.hashing _ _ _ _ _

end Review.Root
