import Review.Proof.Rules

/-! Follow a fixed leaf address in the reverse index. These are circuits,
so a failed comparison masks the output even if the remaining reads run.
Charging each lane its own path avoids assuming a cache or shared work. -/
noncomputable section
namespace Review.Tree
open Ironwood Commitment Drift FiatShamir.Blake3 Binary
open scoped Classical
set_option maxHeartbeats 600000
variable {U A : Type} {l : U → History} {g : Bank U} {d : U → Digest}

def view (f : A → F) (v : Option A) := (v.map f).getD 0

private theorem equal (a : Digest) (h : Cost l g d 0) :
    Cost l g (fun x => d x = a) 257 := by
  refine ((h.fst.wordEq (.fixed a.1)).and (h.snd.wordEq (.fixed a.2))).rewrite ?_
  intro x
  exact propext Prod.ext_iff.symm

private theorem header (ctr : BitVec 64) (tag : BitVec 32)
    {k : U → Key} (h : Cost l g k 0) :
    Cost l g (fun x => (k x).2.2.1 = ctr ∧ (k x).2.2.2.1 = 64 ∧ (k x).2.2.2.2 = tag) 130 :=
  (h.snd.snd.fst.wordEq (.fixed ctr)).and
    ((h.snd.snd.snd.fst.wordEq (.fixed 64)).and (h.snd.snd.snd.snd.wordEq (.fixed tag)))

private def lane (j : Fin 4) (b : Block) := LaneCodec.bits.symm (LaneCodec.quad.symm b j)

private theorem field (j : Fin 4) {b : U → Block} (h : Cost l g b 0) :
    Cost l g (fun x => lane j (b x)) 1 := by
  fin_cases j
  · exact h.fst.fst.pack
  · exact h.fst.snd.pack
  · exact h.snd.fst.pack
  · exact h.snd.snd.pack

inductive Pick : {n : ℕ} → ((Fin n → Block) → F) → Prop
  | one {n : ℕ} : Pick (n := n) (fun _ => 1)
  | read {n : ℕ} (i : Fin n) (j : Fin 4) : Pick fun v => lane j (v i)

private theorem step {n : ℕ} {f : (Fin (n+1) → Block) → F} (h : Pick f) :
    ∃ u : (Fin n → Block) → F, Pick u ∧
      ∃ t : (F → Block → F), (∀ bs b, f (Fin.snoc bs b) = t (u bs) b) ∧
        (∀ {v : U → F} {b : U → Block} (g : Bank U) (l : U → History),
          Cost l g v 0 → Cost l g b 0 → Cost l g (fun x => t (v x) (b x)) 2) ∧
        ∀ b, t 0 b = 0 := by
  cases h with
  | one => exact ⟨_,.one,(fun z _ => z),fun _ _ => rfl,fun _ _ hv _ => hv.pad (by decide),fun _ => rfl⟩
  | read i j =>
    refine Fin.lastCases ?_ ?_ i
    · refine ⟨_,.one,fun z b => z * lane j b,?_,?_,by simp⟩
      · intro bs b
        simp
      · intro v b g l hv hb
        exact hv.mul (field j hb)
    · intro i
      exact ⟨_,.read i j,(fun z _ => z),by simp,fun _ _ hv _ => hv.pad (by decide),fun _ => rfl⟩

private theorem blocks (iv : Digest) (counter : BitVec 64) (n : ℕ) (last : Bool)
    {f : (Fin n → Block) → F} (hf : Pick f) (hd : Cost l g d 0) :
    Cost l g (fun x => view f (Blocks.read Leaf.flags iv counter (treeLog (l x)) n last (d x)))
      (400*(n+1)) := by
  induction n generalizing g d last with
  | zero =>
    have test := equal iv hd
    refine ((test.choose (.fixed (f Fin.elim0)) (.fixed 0) .field).pad (by decide)).rewrite ?_
    intro x
    by_cases h : d x = iv <;> simp [view,Blocks.read,h]
  | succ n ih =>
    obtain ⟨u,hu,t,eq,compute,zero⟩ := step (U := U) hf
    refine Cost.pad (Cost.use (m := 400*(n+1)+134) hd.lookup ?_) (by omega)
    intro g₁ _ got
    have valid := got.fst.and (header counter (Leaf.flags n last) got.snd)
    have recCost := ih false hu got.snd.fst
    refine recCost.use ?_
    intro g₂ inc prev
    refine ((valid.more inc).choose (compute _ _ prev (got.snd.snd.fst.more inc))
      (.fixed 0) .field).rewrite ?_
    intro x
    rw [Blocks.read]
    generalize producer (treeLog (l x)) (d x) = v
    cases v with
    | none => simp [view]
    | some k =>
      rcases k with ⟨cv,b,ctr,len,tag⟩
      simp [guard,view]
      split
      · cases Blocks.read Leaf.flags iv counter (treeLog (l x)) n false cv <;> simp [eq,zero]
      · rfl

private theorem path (s : Commitment.Layout A) (f : A → F)
    (pick : Pick (fun v => f (s.pack.symm v))) (height base i : ℕ) (hd : Cost l g d 0) :
    Cost l g (fun x => view f (Commitment.extract s (treeLog (l x)) height (d x) base i))
      (650*height + 400*(s.blocks+1)) := by
  induction height generalizing g d base with
  | zero =>
    by_cases h : i = base
    · simpa only [Commitment.extract,ite_eq_left h,Layout.read,view,Option.map_map,Function.comp_def,
        Nat.mul_zero,zero_add] using blocks s.iv (s.counter base) s.blocks true pick hd
    · simp only [Commitment.extract,ite_eq_right h]
      exact (Cost.fixed (view f none)).pad (Nat.zero_le _)
  | succ n ih =>
    refine Cost.pad (Cost.use (m := 650*n + 400*(s.blocks+1) + 391) hd.lookup ?_) (by omega)
    intro g₁ _ got
    have valid := got.fst.and ((equal s.iv got.snd.fst).and
      (header 0 4 got.snd))
    by_cases hi : i < base + 2^n
    · have follow := ih base got.snd.snd.fst.fst
      refine ((valid.choose follow (.fixed 0) .field).pad (by omega)).rewrite ?_
      intro x
      rw [Commitment.extract]
      generalize producer (treeLog (l x)) (d x) = v
      rcases v with _|⟨cv,⟨a,b⟩,ctr,len,tag⟩
      · simp [view]
      · simp [guard,hi,view]; split <;> rfl
    · have follow := ih (base+2^n) got.snd.snd.fst.snd
      refine ((valid.choose follow (.fixed 0) .field).pad (by omega)).rewrite ?_
      intro x
      rw [Commitment.extract]
      generalize producer (treeLog (l x)) (d x) = v
      rcases v with _|⟨cv,⟨a,b⟩,ctr,len,tag⟩
      · simp [view]
      · simp [guard,hi,view]; split <;> rfl

theorem read (id : BitVec 16) (b n : ℕ) (width : 2^b = n*4)
    (height : ℕ) (i : Fin (2^height)) (hd : Cost l g d 0)
    (f : Cube b F → F) (pick : f = (fun _ => 1) ∨ ∃ j, f = fun v => v j) :
    Cost l g (fun x => view f ((⟨treeLog (l x),d x⟩ : Root).word
      (LaneCodec.layout id b n width) height i)) (650*height + 400*(n+1)) := by
  apply path _ _ _ _ _ _ hd
  rcases pick with rfl|⟨j,rfl⟩
  · exact .one
  · let k := finProdFinEquiv.symm ((finCongr width) (Drift.Coding.index b j))
    exact .read k.1 k.2

end Review.Tree
