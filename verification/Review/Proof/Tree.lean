import Review.Proof.Pivot

/-! The actual divide-and-conquer solver, including all four matrix
remainders at each reduction. Modulus polynomials depend only on the
fixed evaluation domain. At height h every input has degree ≤ 2^h. -/
noncomputable section
namespace Review.Solver
open Ironwood Ironwood.Coding.Decode Polynomial Finset
open scoped Classical
set_option maxHeartbeats 900000
variable {U : Type} {l : U → Commitment.History} {g : Bank U} {N : ℕ}
    (points : Fin N → F) (keep : U → Finset (Fin N)) (y : U → Fin N → F)

def price (d : ℕ) := 30000*d + 512*d^2

private theorem level (base h : ℕ) (cap : base + 2^h ≤ N) (a : U → Mat) (w : U → Weights) :
    let t := Tree.interval points base h cap
    t.poly.natDegree = 2^h ∧
    let r := fun x => t.solve (keep x) (y x) (a x) (w x)
    Small (2^h) (fun x => (r x).mat) ∧
    ∀ x, (r x).weights.1 + (r x).weights.2 ≤ (w x).1 + (w x).2 + 2^h := by
  let ids := List.ofFn fun i : Fin (2^h) => (⟨base+i.val,by omega⟩ : Fin N)
  have nodup : ids.Nodup := by
    apply List.nodup_ofFn.mpr
    exact fun i j hij => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))
  have len : ids.length = 2^h := List.length_ofFn
  have count := (List.toFinset_card_of_nodup nodup).trans len
  have law := Tree.build_valid points h ids len.le nodup
  have size (x : U) := (card_le_card (inter_subset_left (s₁ := ids.toFinset)
    (s₂ := keep x))).trans count.le
  refine ⟨law.1 ▸ ?_,?_,?_⟩
  · exact Lagrange.natDegree_nodal.trans count
  · intro x
    obtain ⟨p,q,r,s⟩ := (law.2 (keep x) (y x) (a x) (w x)).1.size
    exact ⟨p.mono (size x),q.mono (size x),r.mono (size x),s.mono (size x)⟩
  · intro x
    exact (law.2 (keep x) (y x) (a x) (w x)).1.cost.trans (Nat.add_le_add_left (size x) _)

private theorem budget (d : ℕ) (pos : 0 < d) :
    4*(2*d+1)^2 + (price d + (4*(2*d+1)^2 + (12*(2*d+1)^2 +
      (4*(2*d+1)^2 + (price d + 12*(2*d+1)^2))))) ≤ price (d*2) := by
  unfold price
  nlinarith

theorem solve (base h : ℕ) (cap : base + 2^h ≤ N) {a : U → Mat} {w : U → Weights}
    (ha : Small (2^h) a) (hw : Short w (2^h))
    (ca : Cost l g (fun x => box (a x)) 0) (cw : Cost l g w 0)
    (ck : ∀ i, Cost l g (fun x => i ∈ keep x) 0)
    (cy : ∀ i, Cost l g (fun x => y x i) 0) :
    Cost l g (fun x => output ((Tree.interval points base h cap).solve
      (keep x) (y x) (a x) (w x))) (price (2^h)) := by
  induction h generalizing base g a w with
  | zero =>
    rw [Tree.interval_zero]
    exact (leaf _ ha hw ca cw (ck _) (cy _)).pad (by decide)
  | succ h ih =>
    rw [Tree.interval_succ]
    let d := 2^h
    have pos : 0 < d := Nat.pow_pos (by decide)
    have eq : 2^(h+1) = 2*d := by rw [pow_succ,Nat.mul_comm]
    rw [eq] at ha hw
    have lo : base + 2^h ≤ N := by omega
    have hi : base + 2^h + 2^h ≤ N := by omega
    let left := Tree.interval points base h lo
    let right := Tree.interval points (base+d) h hi
    let u := fun x => (a x).reduce left.poly
    let b := fun x => left.solve (keep x) (y x) (u x) (w x)
    let v := fun x => (a x).reduce right.poly
    let j := fun x => (b x).mat.mul (v x)
    let z := fun x => (j x).reduce right.poly
    let c := fun x => right.solve (keep x) (y x) (z x) (b x).weights
    have ld : left.poly.natDegree = d := (level points keep y base h lo u w).1
    have rd : right.poly.natDegree = d := (level points keep y _ h hi z (fun x => (b x).weights)).1
    have hb : Small d (fun x => (b x).mat) := (level points keep y base h lo u w).2.1
    have hc : Small d (fun x => (c x).mat) :=
      (level points keep y _ h hi z (fun x => (b x).weights)).2.1
    have hj : Small (2*d) j := fun x => by
      rw [two_mul]; exact (hb x).mul (reduced a right.poly rd pos x)
    have low : Short w d := fun x => by have := hw x; omega
    have high : Short (fun x => (b x).weights) d := by
      intro x
      have used : (b x).weights.1 + (b x).weights.2 ≤ (w x).1 + (w x).2 + d :=
        (level points keep y base h lo u w).2.2 x
      have := hw x
      change (b x).weights.1 + (b x).weights.2 + d < 2^32
      omega
    have le : d ≤ 2*d := by omega
    rw [pow_succ]
    refine Cost.pad ?_ (budget d pos)
    refine (reduce left.poly (ld.le.trans le) ha ca).use ?_
    intro g₁ i₁ cu
    refine (ih base lo (reduced a left.poly ld pos) low cu (cw.more i₁)
      (fun k => (ck k).more i₁) (fun k => (cy k).more i₁)).use ?_
    intro g₂ i₂ cb
    refine (reduce right.poly (rd.le.trans le) ha (ca.more (i₁.trans i₂))).use ?_
    intro g₃ i₃ cv
    refine (product hb (reduced a right.poly rd pos) (cb.fst.more i₃) cv).use ?_
    intro g₄ i₄ cj
    refine (reduce right.poly (rd.le.trans le) hj cj).use ?_
    intro g₅ i₅ cz
    have b₅ := cb.more (i₃.trans (i₄.trans i₅))
    have inc := i₁.trans (i₂.trans (i₃.trans (i₄.trans i₅)))
    refine (ih _ hi (reduced j right.poly rd pos) high cz b₅.snd
      (fun k => (ck k).more inc) (fun k => (cy k).more inc)).use ?_
    intro g₆ i₆ cc
    exact (product hc hb cc.fst (b₅.fst.more i₆)).pair cc.snd

end Review.Solver
