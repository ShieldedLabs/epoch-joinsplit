import Rust.Disclosure

/-! Compose the three production stages. The only test left in the
outer game is the ordinary equation on the reconstructed word. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary Simulator Simulator.Flow
open Ironwood.Composition Ironwood.Inner
open Ironwood.Verifier.Recovery (familyStamp)
open EntryCodec (Live)
open Drift Folding
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 7000

/-- Keep the actual intermediate buffers, with the ordered updates
used for direct evaluation on the terminal word. -/
def History (setup : Online.Setup) (off : F128)
    (start : State F128 Outer.First.shape Outer.First.shape.depth)
    (out : Deferred) (z : Pipe.C) :=
  ∃ (d a d₁ b d₂ : Deferred) (x : Pipe.A) (y : Pipe.B)
      (second : State F128 Outer.Second.shape Outer.Second.shape.depth)
      (third : State F128 Outer.Third.shape Outer.Third.shape.depth),
    d.folds.val = [] ∧ d.probes.val = [] ∧ d.links.val = [] ∧
    Chain off a x Outer.First.shape.depth start d ∧
    Carried (s := Outer.First.schedule) (b := Outer.Second.schedule)
      (Pipe.left setup) off x a d₁ second (by decide) ∧
    Chain off b y Outer.Second.shape.depth second d₁ ∧
    Carried (s := Outer.Second.schedule) (b := Outer.Third.schedule)
      (Pipe.right setup) off y b d₂ third (by decide) ∧
    Chain off out z Outer.Third.shape.depth third d₂

attribute [local irreducible] Lane.game Linkage.game Last.game Drift.Table.play Raw.program

theorem pipeline (setup : Online.Setup) (circ : Security.Public → Circuit)
    (layout : Security.Public → Layout) (q : Security.Public)
    {key : outer.Key} (config : Stage.Configured key)
    {input a r frame} (parsed : EntryCodec.Decoded input a r frame)
    {p entry} (bound : First.Bound a p entry)
    {vc batch alpha t} (cross : BridgeProof.Represents 17#usize t key.masks vc batch alpha)
    {f : Channel.Table} {c : Live} {cv : Security.Digest} (clean : InnerDraw.Clean cv c)
    {out word last after}
    (run : outer.protocol.Key.verify_stages (Framing.keyOracle f) key r c entry vc.target =
      ok (.Ok (out,word),last,after))
    {l : Speculation.RawLog} (ok : Sampling.Consistent f l) :
    let off := publicTerm (layout q) (circ q) batch
    let pin := Simulator.pin p a.answers
    ∃ (z : Pipe.C) (h : Last.Column), ∃ used,
      History setup off (Pipe.initial circ layout q pin batch alpha) out z ∧
      out.target = z.ordinary.target + correction off out ∧
      word.val = List.ofFn (h Fin.elim0 ∘ (Drift.Coding.index 7).symm) ∧
      Wire.Aligned a.tailBytes last ⟨a.tailBytes,used⟩ ∧
      ∃ exits, Drift.Table.play f (Raw.program (Pipe.run setup circ layout
        ⟨q,a.commitment,pin,cv,batch,alpha,a.tailBytes⟩)) (Channel.log f l c.oracle) =
        (Channel.log f l after.oracle,if z.ordinary.holds h then some (used,exits) else none) := by
  intro off pin
  obtain ⟨ca,cb,cc,d,e₁,d₁,r₁,c₁,e₂,d₂,r₂,c₂,_,_,_,pa,pb,pc,new,left,right,endRun⟩ :=
    Stage.driver config run
  obtain ⟨_,folds,probes,links⟩ := Draw.post new (init vc.target)
  have first := firstReady circ layout q bound cross new
  have start : Framing.Stored (Channel.empty cv) c.channel :=
    ⟨clean.bound,clean.cv,clean.len,clean.data⟩
  have room : d.folds.val.length + 4 ≤ Usize.max := by rw [folds]; scalar_tac
  have fit : d.probes.val.length + 5*4 + (2+5) ≤ Usize.max := by rw [probes]; scalar_tac
  have space : d.links.val.length < Usize.max := by rw [links]; scalar_tac
  obtain ⟨x,m,y₀,v₁,s₁,w₁,chain₁,carry₁,f₁,l₁,b₁,ready₁,path₁,move₁,stored₁,play₁⟩ :=
    transition (Pipe.left setup) pa.1 pb.1 firstLimits secondLimits (by decide) (by decide)
      (Wire.initial parsed) f start _ rfl first room fit space left ok
  have n₁ : d₁.folds.val.length = 4 := by
    rw [f₁,folds,List.nil_append]
    exact (Verifier.Leaf.length_draws x.path)
  have a₁ : d₁.links.val.length = 1 := by rw [l₁,links]; rfl
  have k₁ : d₁.probes.val.length ≤ 27 := by rw [probes] at b₁; exact b₁
  have room₁ : d₁.folds.val.length + 4 ≤ Usize.max := by scalar_tac
  have fit₁ : d₁.probes.val.length + 5*4 + (2+5) ≤ Usize.max := by scalar_tac
  obtain ⟨y,m',z₀,v₂,s₂,w₂,chain₂,carry₂,f₂,l₂,b₂,ready₂,path₂,move₂,stored₂,play₂⟩ :=
    transition (Pipe.right setup) pb.1 pc.1 secondLimits thirdLimits (by decide) (by decide)
      move₁ f stored₁ _ path₁ ready₁ room₁ fit₁ (by scalar_tac) right ok
  have n₂ : d₂.folds.val.length = 8 := by
    have size : (Verifier.Leaf.draws y.path).length = 4 := Verifier.Leaf.length_draws y.path
    rw [f₂,List.length_append,n₁,size]
  have k₂ : d₂.probes.val.length ≤ 54 := by
    change d₂.probes.val.length ≤ d₁.probes.val.length + 5*4 + (2+5) at b₂
    omega
  have room₂ : d₂.folds.val.length + 5 ≤ Usize.max := by scalar_tac
  have fit₂ : d₂.probes.val.length + 5*5 ≤ Usize.max := by scalar_tac
  obtain ⟨z,h,w₃,_,chain₃,target,_,_,packed,move₃,_,play₃⟩ :=
    disclose pc.1 pc.2 move₂ f stored₂ _ path₂ ready₂ room₂ fit₂ endRun ok
  let A := OuterMerkle.toDigest entry.root
  let B := OuterMerkle.toDigest e₁.root
  let C := OuterMerkle.toDigest e₂.root
  have root : A = a.commitment.digest := by
    unfold A OuterMerkle.toDigest
    rw [bound.1,OuterMerkle.seed_rootBytes]
  refine ⟨z,h,w₃.offset,⟨d,m,d₁,m',d₂,x,y,y₀,z₀,folds,probes,links,chain₁,carry₁,
    chain₂,carry₂,chain₃⟩,target,packed,?_,⟨A,B,C,x.path,y.path,z.path,h⟩,?_⟩
  · simpa only [← move₃.2.2.1] using move₃
  simp only [Pipe.run, ← root]
  exact (play₁ (Lane.first (familyStamp cv A)) (fun v => Linkage.second (familyStamp v A))
    (fun i b => Pipe.second setup A b i)).trans
    ((play₂ ((Linkage.second (familyStamp s₁ A)).lane (familyStamp s₁ B))
      (fun v => Linkage.third (familyStamp v A) (familyStamp v B))
      (fun j c => Pipe.final A B c x j)).trans
      (play₃ ((Linkage.third (familyStamp s₂ A) (familyStamp s₂ B)).lane (familyStamp s₂ C))
        (Pipe.exit A B C x y)))

end Ironwood.Verifier.Rust.Fold
