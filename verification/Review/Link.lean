import Review.First

/-! An honest transition between two folding stages. The earlier column
determines the new table. Only the sampled symbols of that column and
the omitted-lane openings appear on the wire. -/
noncomputable section
namespace Review.Sender
open DriftLab Binary Folding Ironwood Boundary Check Online Outer Inner
open Review.OuterProof
open scoped Classical
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 900000

abbrev TableAt (s : Schedule) := Table GF128 s.shape.m s.shape.depth
abbrev Stage (s : Schedule) := Result s.shape s.shape.depth
abbrev Sample (s : Schedule) := Fin s.queries ↪ s.Position

variable {s : Schedule} {b : Shape}

def Faithful (s : Schedule) (u : TableAt s) (r : Stage s) :=
  r.exit.exact r.column ∧ Wire.linear r.exit ∧ r.exit.path.apply u = r.column

abbrev Split (s : Schedule) (b : Shape) :=
  Table GF128 s.shape.m 0 ≃ₗ[GF128] Table GF128 b.m b.depth

def values (s : Schedule) (r : Stage s) (pos : Sample s) :=
  fun j => encode (r.column Fin.elim0) (pos j).val

variable (layout : Split s b) (u : TableAt s) (tree : Tree s.logN) (r : Stage s)

theorem carryTrue (fits : s.shape.m ≤ s.logN) (small : s.logN ≤ 64)
    (valid : Faithful s u r) (pos : Sample s) (w : Link.Index r.exit s.queries → GF128) :
    (carry (s := s) (b := b) (fun t i => encode t i.val) layout.symm r.exit pos
      (values s r pos) w).holds (layout r.column) := by
  let code := RS.Additive.code (s := s) (RS.domain s small) fits
  have eq : (fun t (i : s.Position) => encode t i.val) = code.encode := by
    funext t i
    exact encode_eq fits small t i
  rw [eq,carry_eq]
  apply Batch.honest
  obtain ⟨⟨_,ordinary,anchors,fresh⟩,linear,_⟩ := valid
  unfold Wire.linear at linear
  simp only [Binary.Sum.holds,Binary.Sum.value,linear,Pi.zero_apply,zero_mul,zero_add] at ordinary
  constructor
  · change Equation.dot _ (layout.symm (layout r.column)) = _
    rw [layout.symm_apply_apply]
    exact ordinary
  rintro (i|i|i)
  · change Equation.dot _ (layout.symm (layout r.column)) = _
    rw [layout.symm_apply_apply]
    exact anchors i
  · change Equation.dot _ (layout.symm (layout r.column)) = _
    rw [layout.symm_apply_apply]
    exact fresh i
  · change code.encode (layout.symm (layout r.column) Fin.elim0) (pos i) = _
    rw [layout.symm_apply_apply]
    exact (encode_eq fits small _ _).symm

structure Next (s : Schedule) (b : Shape) where
  pin : Fin b.anchors → GF128
  positions : Link.Trial
  weights : Link.Trial
  old : Online.Disclosure s
  result : Result b b.depth

def Next.message (z : Next s b) : LinkMessage b :=
  ((z.pin,z.positions,z.weights,()),z.result.message)

def positions (ids : List Link.Trial) (pin : Link.Context GF128 s.shape b) :=
  Search.find (O := transition s b) (fun i => .outside (.positions pin i))
    (m := 2^queryBits) (fun _ => Equiv.refl (Link.Reservation s.Position s.queries)) ids

def weights (ids : List Link.Trial) (z : Link.Opened GF128 s.Position s.shape b s.queries) :=
  Search.find (O := transition s b) (fun i => .outside (.weights z i))
    (m := 2^13) (fun _ => Equiv.refl (Link.Mix z)) ids

variable (ids : List Link.Trial) (nonces : List (Nonce b))

def next : Check (transition s b) (Next s b) := do
  require (Commitment.Projection.coefficient r.exit.path ≠ 0)
  let t := layout r.column
  let points ← ask (O := transition s b) .entry
  let y := fun j => eval (points j) t
  let pin : Link.Context GF128 s.shape b := (r.exit,⟨points,y⟩)
  let (i,pos,_) ← positions (s := s) ids pin
  let old : Online.Disclosure s := ⟨OuterProof.reveal (encoded s u) tree pos,values s r pos⟩
  let (j,w) ← weights (s := s) ids (b := b) ⟨pin,i.1,0,pos⟩
  let claim := carry (s := s) (b := b) (fun v k => encode v k.val) layout.symm r.exit pos old.values w
  let out ← rounds (Link.Result Routes.Closed) nonces b.depth (Folding.start claim points y) t
  pure ⟨y,i,j,old,out⟩

/-- Replay the complete public link, including hashing on the raw branch
between the two work searches. Each hash is already in the committed tree. -/
theorem nextCorrect
    (port : ∀ {A : Type}, Check (transition s b) A → Check Online.Oracle A)
    (h : Online.Log) (l : DriftLab.Log (transition s b))
    (read : ∀ {A} (p : Check (transition s b) A) y, Pass h (port p) y ↔ Pass l p y)
    (fits : s.shape.m ≤ s.logN) (small : s.logN ≤ 64)
    {n : ℕ} (id : BitVec 16) (width : 2^s.shape.depth = n*4)
    (a : Stamp) (root : a.root = tree.digest)
    (built : (commit id width (encoded s u)).replay h = some tree)
    (valid : Faithful s u r) (z : Next s b)
    (sent : Pass h (port (next layout u tree r ids nonces)) z) :
    (∃ y, Pass h (link port layout.symm id width a r.exit z.message z.old) y ∧
      Pass h (port (folds y z.message.2)) z.result.exit) ∧
    z.result.exit.exact z.result.column ∧ Wire.linear z.result.exit ∧
      z.result.exit.path.apply (layout r.column) = z.result.column := by
  rw [read] at sent
  simp only [next,pass_bind,pass_ask,pass_require,pass_pure] at sent
  obtain ⟨_,coeff,p,entry,⟨i,pos,tape⟩,sample,⟨j,w⟩,mix,out,round,rfl⟩ := sent
  let t := layout r.column
  let y := fun k => eval (p k) t
  let pin : Link.Context GF128 s.shape b := (r.exit,⟨p,y⟩)
  let opened : Link.Opened GF128 s.Position s.shape b s.queries := ⟨pin,i.1,0,pos⟩
  have draw : l.lookup (.outside (.positions pin i)) = some (0,pos,tape) :=
    Search.winner (O := transition s b) (fun k => .outside (.positions pin k))
      (m := 2^queryBits) (fun _ => Equiv.refl (Link.Reservation s.Position s.queries))
      _ _ _ _ sample
  have coins : l.lookup (.outside (.weights opened j)) = some (0,w) :=
    Search.winner (O := transition s b) (fun k => .outside (.weights opened k))
      (m := 2^13) (fun _ => Equiv.refl (Link.Mix opened)) _ _ _ _ mix
  let c := carry (s := s) (b := b) (fun v k => encode v k.val) layout.symm r.exit pos (values s r pos) w
  let start := Folding.start (s := b) c p y
  have initial : start.exact t :=
    ⟨trivial,carryTrue layout u r fits small valid pos w,fun _ => rfl,fun k => Fin.elim0 k⟩
  obtain ⟨played,final⟩ := correct _ nonces l t start t out rfl initial rfl round
  refine ⟨⟨start,?_,?_⟩,final⟩
  · have auth := (columnAuthentic id width tree pos fits small u h _ _ valid.2.2 built).mpr coeff
    simp only [link,Next.message,pass_bind,read,pass_ask,pass_require,pass_pure,root]
    refine ⟨p,entry,(0,pos,tape),draw,(),⟨valid.1.1,valid.2.1,rfl⟩,True,?_,(),trivial,
      (0,w),coins,(),rfl,rfl⟩
    rw [pass_key,pass_use]
    rw [scope_replay] at auth
    exact auth
  · rw [read,Boundary.folds,pass_use]
    exact played

end Review.Sender
