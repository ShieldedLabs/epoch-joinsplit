import Boundary.ProjectColumn
import Boundary.PrefixChain

/-! Public input to the extractor's linear solve. The proof applies to
every successful decoder read, including histories which did not arise
in an actual security experiment. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Project
open DriftLab Folding Security FieldStream Speculation Ironwood.Inner Outer Binary
open scoped Classical
set_option maxHeartbeats 840000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6500

structure Problem where
  a : Digest
  b : Digest
  c : Digest
  first : Binary.Path GF128 First.shape.depth 0
  second : Binary.Path GF128 Second.shape.depth 0
  last : Pending 0
  tail : Terminal.Tail GF128

def Problem.exit (p : Problem) (col : Last.Column) : Online.Exits :=
  ⟨p.a,p.b,p.c,p.first,p.second,p.last.path,col⟩

def Problem.solution (p : Problem) := Solves p.last p.tail

def Problem.count (p : Problem) : ℕ :=
  let recent : Σ k, Fin k → Evaluation GF128 7 0 := p.last.recent
  recent.1

def Problem.correct (p : Problem) (z : Online.Exits) :=
  p.count = 5 ∧ p.exit z.column = z ∧ ∀ col, p.solution col ↔ col = z.column

variable (f : Channel.Table)

def outer (a cv : Digest) (bytes : ByteArray) : Option Problem := do
  let (d,v,x) ← stage f (s := First.shape) (push f) (by decide) _ cv ⟨bytes,0⟩ .start
  let (e,w,b) ← link f First.schedule Second.shape (by decide) d v
  let (g,t,y) ← stage f (s := Second.shape) (push f) (by decide) _ e w .start
  let (j,u,c) ← link f Second.schedule Third.shape (by decide) g t
  let (_,r,z) ← stage f (track f) (by decide) _ j u (start f c)
  let (suffix,_) ← r.take 96
  return ⟨a,b.key.2.1,c.key.2.1,x,y,z,suffix⟩

variable {circ : Public → Composition.Circuit} {layout : Public → Composition.Layout}
    {u : Security.Setup} {z : Online.Exits}

attribute [local irreducible] Lane.game Linkage.game Last.game stage link

theorem outer_ok {data : Input} {used : ℕ}
    (h : eval f (Pipe.finish circ layout u data) = some (used,z)) :
    ∃ p, outer f data.root data.cv data.remaining = some p ∧ p.correct z := by
  unfold Pipe.finish Pipe.run at h
  obtain ⟨d,v,x,first,more⟩ := path_ok f _ _ h
  unfold Pipe.first at more
  obtain ⟨e,w,b,left,_,next⟩ := link_ok f more
  obtain ⟨g,t,y,second,more⟩ := path_ok f _ _ next
  unfold Pipe.second at more
  obtain ⟨j,r,c,right,_,last⟩ := link_ok f more
  obtain ⟨_,q,a,third,done⟩ := stage_ok f _ (track f) pending (track_eq f _) _ last
  unfold Pipe.final at done
  obtain ⟨suffix,_,read,count,_,col,eq,unique⟩ := terminal f done
  have found : z = Online.Exits.mk data.root b.key.2.1 c.key.2.1 x.path y.path a.path col :=
    congrArg Prod.snd eq
  subst z
  refine ⟨⟨data.root,b.key.2.1,c.key.2.1,x.path,y.path,pending a,suffix⟩,?_,count,rfl,unique⟩
  simp only [outer,bind,Option.pure_def]
  erw [first,Option.bind_some,left,Option.bind_some,second,Option.bind_some,right,
    Option.bind_some,third,Option.bind_some,read,Option.bind_some]

def read (d : Digest) (x : Public) (π : Proof) (l : History) : Option Problem := do
  let a ← Verifier.Recovery.parse (Entry.words x) π
  let f := Entry.table l
  outer f a.root (Chain.run f d (Chain.instructions x a)) a.tailBytes

theorem reader {seed : Security.Setup → Digest} {x : Public} {π : Proof} {l : History}
    (h : (Machine.reader circ (Pipe.finish circ layout) seed).reader u x π l = some z) :
    ∃ p, read (seed u) x π l = some p ∧ p.correct z := by
  obtain ⟨a,pin,batch,scalar,used,parsed,run⟩ := Chain.reader circ x h
  rw [play _ _ (empty _)] at run
  obtain ⟨p,ok,sol⟩ := outer_ok _ run
  rw [read,parsed,Option.bind_eq_bind,Option.bind_some]
  exact ⟨p,ok,sol⟩

end Ironwood.Boundary.Simulator.Flow.Project
