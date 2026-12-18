import Rust.LinkDot

/-! Read the three stage histories backwards, starting at the actual
reconstructed word. All contributions use the same 13 challenges. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Drift Folding Binary
open Ironwood.Boundary Simulator.Flow
open Drift.Address Ironwood.Composition
set_option maxHeartbeats 2400000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 7000

private theorem chain_links {s : Shape} {off d out n} {x : State F128 s n} {z}
    (h : Chain off out z n x d) : out.links = d.links := by
  induction n generalizing d with
  | zero =>
    obtain ⟨_,rfl⟩ := h
    rfl
  | succ n ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,links,_,tail⟩ := h
    exact (ih tail).trans links

def pulledTable (word rs : List F128) : Word := fun i j => pulled word rs (flat i j)

private theorem combine_dot {a b c d e f p i j : F128} (last : f-p = e)
    (right : e = d+j) (second : d = c) (left : c = b+i) (first : b = a) :
    f = a + (p + i + j) := by
  rw [sub_eq_iff_eq_add.mp last,right,second,left,first]
  abel

theorem History.dot {scalar : F128} {off start out z} (hist : History (Review.Protocol.setup scalar) off start out z)
    {l r : Link} (links : out.links.val = [l,r])
    {v : List F128} {h : Outer.Terminal.Column F128}
    (word : v = List.ofFn (h Fin.elim0 ∘ (Drift.Coding.index 7).symm)) :
    Outer.Equation.dot z.ordinary.linear h =
      Outer.Equation.dot (current start) (pulledTable v out.folds.val) +
        extras scalar out (h Fin.elim0) l r := by
  obtain ⟨d,a,d₁,b,d₂,x,y,u,w,empty,none,base,first,left,second,right,last⟩ := hist
  let col := h Fin.elim0
  obtain ⟨r₅,path₅,c₃⟩ := last.dot (rs := out.folds.val) col (t := 0) Fin.elim0
    (by simp) rfl
  obtain ⟨path₂,j,js,e₂⟩ := right.dot r₅ col path₅ (by decide) rfl
    (test_split r₅ col rfl) Review.Protocol.secondaryTaps scalar (fun i => sheared Review.Protocol.secondaryTaps scalar
      (by decide) (by decide) (by decide) i r₅ col (by decide) (by decide))
  obtain ⟨r₉,path₉,c₂⟩ := second.dot col r₅ path₂ rfl
  obtain ⟨path₁,i,is,e₁⟩ := left.dot r₉ col path₉ (by decide) rfl
    (test_split (n := 4) (m := 12) r₉ col rfl) Review.Protocol.primaryTaps scalar (fun i => sheared Review.Protocol.primaryTaps scalar
      (by decide) (by decide) (by decide) i r₉ col (by decide) (by decide))
  obtain ⟨r₁₃,path,c₁⟩ := first.dot col r₉ path₁ rfl
  rw [chain_links last,js,chain_links second,is,chain_links first,base] at links
  change [i,j] = [l,r] at links
  obtain ⟨rfl,rfl⟩ := List.cons.inj links |>.imp_right (fun h => (List.cons.inj h).1)
  rw [empty,List.nil_append] at path
  have init : test r₁₃ col (by decide : Outer.First.shape.depth+Outer.First.shape.m = _)
      = pulledTable v out.folds.val := by
    rw [word,path]; exact initial_test col r₁₃
  have endWord : test (k := 0) Fin.elim0 col
      (by decide : 0+Outer.Third.shape.m = 0+7) = h := terminal_test h
  have zero : probes out.folds.val col d = 0 := by rw [probes,none]; rfl
  rw [endWord] at c₃
  rw [init,zero,sub_zero] at c₁
  exact combine_dot c₃ e₂ c₂ e₁ c₁

end Ironwood.Verifier.Rust.Fold
