import Rust.Pipeline
import Rust.ProbeTerms
import Rust.LinkTerm

/-! Recover the slice bounds of every deferred contribution from
the three stage histories. No dimensions are supplied by the prover. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open Aeneas Aeneas.Std
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary Simulator.Flow
open DriftLab Folding
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

private def Bounded (d : Deferred) := ∀ term ∈ d.probes.val,
  7 ≤ term.1.point.val.length ∧ term.1.point.val.length ≤ 20

private theorem add {k m n : ℕ} {xs : Fin k → Binary.Evaluation F128 m n}
    {v : Buffer} {d out : Deferred} {ws : List F128}
    (old : Bounded d) (all : All v.slice xs) (lo : 7 ≤ m) (hi : m+n ≤ 20)
    (append : out.probes.val = d.probes.val ++ v.val.zip ws) : Bounded out := by
  rintro ⟨e,w⟩ mem
  rw [append,List.mem_append] at mem
  rcases mem with prev | fresh
  · exact old _ prev
  obtain ⟨i,h,rfl⟩ := List.getElem_of_mem (List.of_mem_zip fresh).1
  change i < v.slice.val.length at h
  obtain ⟨e,get,ok⟩ := all.2 ⟨i,h.trans_eq all.1⟩
  rw [List.getElem?_eq_getElem h,Option.some.injEq] at get
  change 7 ≤ v.slice.val[i].point.val.length ∧ v.slice.val[i].point.val.length ≤ 20
  rw [get,ok.1,Wire.coordinates,List.length_append,List.length_ofFn,List.length_ofFn]
  omega

private theorem chain_bounds {s : Shape} {off d out n} {x : State F128 s n} {z}
    (h : Chain off out z n x d) (old : Bounded d) (lo : 7 ≤ s.m) (hi : s.m+n ≤ 20) :
    Bounded out ∧ out.folds.val.length = d.folds.val.length + n ∧ out.links = d.links := by
  induction n generalizing d with
  | zero =>
    obtain ⟨_,rfl⟩ := h
    exact ⟨old,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨y,b,a,r,_,_,_,_,_,fold,links,update,rest⟩ := h
    have bounded : Bounded b := by
      cases n with
      | zero =>
        unfold Bounded
        rw [update.2.1]
        exact old
      | succ =>
        obtain ⟨_,_,v,all,new⟩ := update
        exact add old all lo (by omega) new
    obtain ⟨ok,sz,kept⟩ := ih rest bounded (by omega)
    exact ⟨ok,by rw [sz,fold,List.length_append,List.length_singleton]; omega,kept.trans links⟩

private theorem link_bounds {s b : Outer.Schedule} {K : Type}
    {L : Outer.Link F128 s.Position K s.shape b.shape s.queries}
    {off x d out y small} (h : Carried L off x d out y small)
    (old : Bounded d) (lo : 7 ≤ s.shape.m) (hi : s.shape.m ≤ 20) :
    Bounded out ∧ out.folds = d.folds ∧
    ∃ l, out.links.val = d.links.val ++ [l] ∧
      ∀ n rs, d.folds.val.length + n = rs.length → Native.StoredLink s n rs l := by
  obtain ⟨_,_,pos,_,w,buf,ids,weights,_,_,exit,same,added,links,draw,order⟩ := h
  exact ⟨add old exit.all lo hi added,same,_,links,
    fun _ _ sz => ⟨sz,pos,small,queryWeights (s := s) w,order,draw⟩⟩

theorem History.buffers {setup off start out z} (h : History setup off start out z) :
    out.folds.val.length = 13 ∧
    (∀ p ∈ out.probes.val, Native.Fits out.folds.val p) ∧
    ∃ l r, out.links.val = [l,r] ∧ Native.StoredLink Outer.First.schedule 9 out.folds.val l ∧
      Native.StoredLink Outer.Second.schedule 5 out.folds.val r := by
  obtain ⟨d,a,d₁,b,d₂,x,y,u,v,empty,none,base,first,left,second,right,last⟩ := h
  have old : Bounded d := by simp [Bounded,none]
  obtain ⟨a₀,a₁,a₂⟩ := chain_bounds first old (by decide) (by decide)
  obtain ⟨b₀,b₁,l,b₂,pl⟩ := link_bounds left a₀ (by decide) (by decide)
  obtain ⟨c₀,c₁,c₂⟩ := chain_bounds second b₀ (by decide) (by decide)
  obtain ⟨d₀,d₃,r,d₄,pr⟩ := link_bounds right c₀ (by decide) (by decide)
  obtain ⟨e₀,e₁,e₂⟩ := chain_bounds last d₀ (by decide) (by decide)
  rw [empty] at a₁
  rw [b₁,a₁] at c₁
  rw [d₃,c₁] at e₁
  have len : out.folds.val.length = 13 := e₁
  refine ⟨len,?_,l,r,?_,pl _ _ (by rw [a₁,len]; rfl),pr _ _ (by rw [c₁,len]; rfl)⟩
  · intro p hp
    rw [Native.Fits,len]; exact e₀ p hp
  · rw [e₂,d₄,c₂,b₂,a₂,base]; rfl

theorem Chain.linear {s : Shape} {off d out n} {x : State F128 s n} {z}
    (h : Chain off out z n x d) (init : Outer.Wire.linear x) : Outer.Wire.linear z := by
  induction n generalizing d with
  | zero =>
    obtain ⟨rfl,_⟩ := h
    exact init
  | succ n ih =>
    obtain ⟨y,b,_,_,_,_,_,_,stays,_,_,_,rest⟩ := h
    exact ih rest (stays init)

theorem History.holds_iff {setup off start out z} (hist : History setup off start out z)
    (v : Outer.Terminal.Column F128) :
    z.ordinary.holds v ↔ Outer.Equation.dot z.ordinary.linear v = z.ordinary.target := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,right,last⟩ := hist
  obtain ⟨_,_,_,_,_,_,_,_,startEq,_⟩ := right
  have linear := last.linear (by rw [startEq]; rfl)
  unfold Outer.Wire.linear at linear
  simp only [Binary.Sum.holds,Binary.Sum.value,linear,Pi.zero_apply,zero_mul,zero_add]
  rfl

end Ironwood.Verifier.Rust.Fold
