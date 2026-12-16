import Boundary.Extraction
import Proofs.Transaction.Public.StatementCodec

/-! Both sides of the extractor have unambiguous encodings.
Fixed fields can be cancelled even with an arbitrary suffix. -/
namespace Ironwood.Boundary
open Security RecoveryJoinSplit

private def Code {α : Type} (f : α → Bytes) :=
  ∀ {x y : α} {l r : Bytes}, f x ++ l = f y ++ r → x = y ∧ l = r

private theorem vector {n : ℕ} : Code (fun x : HashBased.Bytes n => x.toList) := by
  intro x y l r h
  obtain ⟨e,t⟩ := List.append_inj h (by simp)
  exact ⟨Vector.toList_inj.mp e,t⟩

private theorem field {x y : Base} {l r : Bytes}
    (h : le 32 x.val ++ l = le 32 y.val ++ r) : x = y ∧ l = r := by
  have bound (z : Base) : z.val < 2^(8*32) := z.isLt.trans (by decide)
  obtain ⟨e,t⟩ := vector h
  exact ⟨Fin.ext (Statement.le_injective_of_lt (bound x) (bound y) e),t⟩

private theorem bits {n : ℕ} {x y : BitVec (8*n)} {l r : Bytes}
    (h : le n x.toNat ++ l = le n y.toNat ++ r) : x = y ∧ l = r := by
  obtain ⟨e,t⟩ := vector h
  exact ⟨BitVec.eq_of_toNat_eq (Statement.le_injective_of_lt x.isLt y.isLt e),t⟩

private theorem many {α : Type} {f : α → Bytes} (ok : Code f) (n : ℕ) :
    Code (fun x : Fin n → α => (List.ofFn x).flatMap f) := by
  induction n with
  | zero => intro x y l r h; exact ⟨Subsingleton.elim _ _,h⟩
  | succ n ih =>
    intro x y l r h
    simp only [List.ofFn_succ,List.flatMap_cons,List.append_assoc] at h
    obtain ⟨e,t⟩ := ok h
    obtain ⟨rest,t⟩ := ih t
    refine ⟨?_,t⟩
    funext i
    exact Fin.cases e (fun j => congrFun rest j) i

private theorem digest : Code digestBytes := by
  rintro ⟨a,b⟩ ⟨c,d⟩ l r eq
  simp only [digestBytes,List.append_assoc] at eq
  obtain ⟨rfl,h⟩ := bits (n := 16) eq
  obtain ⟨rfl,rfl⟩ := bits (n := 16) h
  exact ⟨rfl,rfl⟩

theorem history_length (l : History) : (historyBytes l).length = 176 * l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [historyBytes,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    rw [historyBytes] at ih
    rw [ih,add_comm]
    simp [digestBytes,le,HashBased.le]

private theorem flat_size {α β : Type} (f : α → List β) (k : ℕ)
    (size : ∀ a, (f a).length = k) (l : List α) :
    (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.length_append,size,ih,List.length_cons,
      Nat.mul_succ,add_comm]

def rsInputBytes (x : Public) (π : Proof) (l : History) :=
  x.toList ++ le 8 π.size ++ π.data.toList ++ historyBytes l

theorem input_length (x : Public) (π : Proof) (l : History) :
    (rsInputBytes x π l).length = 208 + π.size + 176*l.length := by
  simp only [rsInputBytes,List.length_append,Vector.length_toList,le,HashBased.le,
    Array.length_toList,ByteArray.size_data,history_length]

private theorem record : Code (fun z => historyBytes [z]) := by
  intro z w l r eq
  rcases z with ⟨⟨cv,⟨a,b⟩,ctr,n,f⟩,x,y⟩
  rcases w with ⟨⟨cv',⟨a',b'⟩,ctr',n',f'⟩,x',y'⟩
  simp only [historyBytes,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] at eq
  obtain ⟨rfl,h1⟩ := digest eq
  obtain ⟨rfl,h2⟩ := digest h1
  obtain ⟨rfl,h3⟩ := digest h2
  obtain ⟨rfl,h4⟩ := bits (n := 8) h3
  obtain ⟨rfl,h5⟩ := bits (n := 4) h4
  obtain ⟨rfl,h6⟩ := bits (n := 4) h5
  obtain ⟨rfl,h7⟩ := digest h6
  obtain ⟨rfl,h8⟩ := digest h7
  exact ⟨rfl,h8⟩

theorem history_unique : Function.Injective historyBytes := by
  intro l r eq
  have len := congrArg List.length eq
  rw [history_length,history_length] at len
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons z l ih =>
    cases r with
    | nil => simp at len
    | cons w r =>
      have cons (a : Key × Answer) (t : History) :
          historyBytes (a :: t) = historyBytes [a] ++ historyBytes t :=
        List.flatMap_append (xs := [a]) (ys := t)
      rw [cons z l, cons w r] at eq
      obtain ⟨rfl,tail⟩ := record eq
      rw [ih tail (by simpa using len)]

/-- A bounded proof cannot change where the raw log begins. This also
covers repeated keys, malformed records and arbitrary byte contents. -/
theorem input_unique {x x' : Public} {π π' : Proof} {l l' : History}
    (size : π.size ≤ 83564) (size' : π'.size ≤ 83564)
    (eq : rsInputBytes x π l = rsInputBytes x' π' l') :
    x = x' ∧ π = π' ∧ l = l' := by
  simp only [rsInputBytes,List.append_assoc] at eq
  obtain ⟨rfl,t⟩ := vector eq
  obtain ⟨lengths,tail⟩ := vector t
  have same : π.size = π'.size :=
    Statement.le_injective_of_lt (n := 8) (by omega) (by omega) lengths
  obtain ⟨data,log⟩ := List.append_inj tail (by simp [same])
  exact ⟨rfl,ByteArray.ext (Array.toList_inj.mp data),history_unique log⟩

private theorem point : Code pointBytes := by
  intro x y l r h
  cases x <;> cases y <;> simp [pointBytes] at h
  · exact ⟨rfl,h⟩
  · obtain ⟨rfl,hx⟩ := field h
    obtain ⟨rfl,rfl⟩ := field hx
    exact ⟨rfl,rfl⟩

private theorem opening : Code openingBytes := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ l r h
  simp only [openingBytes,List.append_assoc] at h
  obtain ⟨rfl,hp⟩ := point h
  obtain ⟨rfl,hv⟩ := vector hp
  obtain ⟨rfl,rfl⟩ := bits (n := 8) hv
  exact ⟨rfl,rfl⟩

theorem witness_unique : Function.Injective witnessBytes := by
  have input : Code (fun i : Input => openingBytes i.toOpening ++ [i.internal.toUInt8] ++
      le 32 i.rho.val ++ le 4 i.position.toNat ++ (List.ofFn i.siblings).flatMap Vector.toList) := by
    rintro ⟨⟨a,b,c⟩,d,e⟩ ⟨⟨f,g,h⟩,i,j⟩ l r eq
    simp only [List.append_assoc,List.cons_append,List.nil_append] at eq
    obtain ⟨rfl,ho⟩ := opening eq
    obtain ⟨tag,ht⟩ := List.cons.inj ho
    have bit : ∀ x y : Bool, x.toUInt8 = y.toUInt8 → x = y := by decide
    obtain rfl := bit b g tag
    obtain ⟨rfl,hf⟩ := field ht
    obtain ⟨rfl,hb⟩ := bits (n := 4) hf
    obtain ⟨rfl,rfl⟩ := many vector 32 hb
    exact ⟨rfl,rfl⟩
  have output : Code (fun o : Output => openingBytes o.toOpening ++ pointBytes o.pk) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ l r eq
    simp only [List.append_assoc] at eq
    obtain ⟨rfl,ho⟩ := opening eq
    obtain ⟨rfl,rfl⟩ := point ho
    exact ⟨rfl,rfl⟩
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ eq
  have h := congrArg (fun v : Bytes => v ++ []) eq
  dsimp only [witnessBytes] at h
  simp only [List.append_assoc] at h
  obtain ⟨rfl,hv⟩ := vector h
  simp only [List.append_assoc] at input
  obtain ⟨rfl,hi⟩ := many input 2 hv
  obtain ⟨rfl,_⟩ := many output 2 hi
  rfl

private theorem flat_bound {α β : Type} (f : α → List β) (k : ℕ)
    (size : ∀ a, (f a).length ≤ k) (l : List α) :
    (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (size a)

/-- A full witness uses at most 2,704 bytes.
Identity points have shorter encodings. -/
theorem witness_bound (w : Transfer) : (witnessBytes w).length ≤ 2704 := by
  have pt (x : Point) : (pointBytes x).length ≤ 65 := by
    cases x <;> simp [pointBytes,le,HashBased.le]
  have op (x : Opening) : (openingBytes x).length ≤ 105 := by
    simp only [openingBytes,List.length_append,Vector.length_toList,le,HashBased.le]
    have := pt x.gd
    omega
  rw [witnessBytes,List.length_append,List.length_append,Vector.length_toList]
  have h := flat_bound (fun i : Input => openingBytes i.toOpening ++ [i.internal.toUInt8] ++
      le 32 i.rho.val ++ le 4 i.position.toNat ++ (List.ofFn i.siblings).flatMap Vector.toList)
    1166 (by
      intro i
      simp only [List.length_append]
      rw [flat_size _ 32 (by intro; simp),List.length_ofFn]
      simp only [List.length_cons,List.length_nil,le,HashBased.le,
        Vector.length_toList]
      have := op i.toOpening
      omega) (List.ofFn w.inputs)
  have g := flat_bound (fun o : Output => openingBytes o.toOpening ++ pointBytes o.pk) 170
    (fun o => by rw [List.length_append]; exact Nat.add_le_add (op _) (pt _)) (List.ofFn w.outputs)
  rw [List.length_ofFn] at h g
  omega

end Ironwood.Boundary
