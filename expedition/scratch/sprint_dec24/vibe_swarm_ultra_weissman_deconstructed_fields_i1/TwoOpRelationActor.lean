import Std

/- The domain is an inductively generated family of actual relations.
   Membership witnesses live in Prop, so two derivations of the same
   relation cannot have different images. No closure of the range is
   required. All complements are relative to the complete square. -/
namespace TwoOp

universe u v w

abbrev Rel (A : Type u) := A → A → Prop
variable {A : Type u} {M R S : Rel A}

def nor (R S : Rel A) : Rel A := fun x y => ¬ (R x y ∨ S x y)
def comp (R S : Rel A) : Rel A := fun x z => ∃ y, R x y ∧ S y z
def flipR (R : Rel A) : Rel A := fun x y => R y x
def neg (R : Rel A) : Rel A := fun x y => ¬ R x y
def meet (R S : Rel A) : Rel A := fun x y => R x y ∧ S x y
def joinR (R S : Rel A) : Rel A := fun x y => R x y ∨ S x y
def empty : Rel A := fun _ _ => False
def full : Rel A := fun _ _ => True
def diag : Rel A := fun x y => x = y
def point (a : A) : Rel A := fun x y => x = a ∧ y = a
def Separates (M : Rel A) : Prop := ∀ x y, (∀ z, M z x ↔ M z y) → x = y
def Below (R S : Rel A) : Prop := ∀ x y, R x y → S x y

theorem rel_ext (h : ∀ x y, R x y ↔ S x y) : R = S :=
  funext fun x => funext fun y => propext (h x y)

inductive Gen (M : Rel A) : Rel A → Prop where
  | base : Gen M M
  | back : Gen M (flipR M)
  | atom (a : A) : Gen M (point a)
  | gate {R S : Rel A} : Gen M R → Gen M S → Gen M (nor R S)
  | mul {R S : Rel A} : Gen M R → Gen M S → Gen M (comp R S)

theorem Gen.rev (r : Gen M R) : Gen M (flipR R) := by
  induction r with
  | base => exact .back
  | back => exact .base
  | atom a =>
    have e : flipR (point a) = point a := rel_ext fun _ _ => and_comm
    rw [e]
    exact .atom a
  | gate _ _ ih ik => exact .gate ih ik
  | @mul P Q _ _ ih ik =>
    have e : flipR (comp P Q) = comp (flipR Q) (flipR P) := by
      apply rel_ext
      intro x y
      exact ⟨fun ⟨z,h,k⟩ => ⟨z,k,h⟩, fun ⟨z,k,h⟩ => ⟨z,h,k⟩⟩
    rw [e]
    exact .mul ik ih

structure Actor (M : Rel A) where
  act : ∀ {R}, Gen M R → Rel A
  gate : ∀ {R S} (r : Gen M R) (s : Gen M S),
    act (.gate r s) = nor (act r) (act s)
  mul : ∀ {R S} (r : Gen M R) (s : Gen M S),
    act (.mul r s) = comp (act r) (act s)
  fixed : act .base = M

theorem neg_eq (R : Rel A) : neg R = nor R R := by
  apply rel_ext
  simp [nor, neg]
theorem join_eq (R S : Rel A) : joinR R S = neg (nor R S) := by
  apply rel_ext
  intro x y
  exact ⟨fun p n => n p, Classical.byContradiction⟩
theorem meet_eq (R S : Rel A) : meet R S = nor (neg R) (neg S) := by
  apply rel_ext
  simp [neg, nor, meet]
theorem empty_eq (M : Rel A) : empty = nor M (neg M) := by
  apply rel_ext
  simp [nor, empty, neg]
theorem full_eq : (full : Rel A) = neg empty := by
  apply rel_ext
  simp [neg, empty, full]

theorem Gen.compl (r : Gen M R) : Gen M (neg R) := neg_eq R ▸ r.gate r
theorem Gen.union (r : Gen M R) (s : Gen M S) : Gen M (joinR R S) := by
  rw [join_eq]
  exact (r.gate s).compl
theorem Gen.inter (r : Gen M R) (s : Gen M S) : Gen M (meet R S) := by
  rw [meet_eq]
  exact r.compl.gate s.compl
theorem Gen.zero (M : Rel A) : Gen M empty := by
  rw [empty_eq M]
  exact Gen.base.gate Gen.base.compl
theorem Gen.one (M : Rel A) : Gen M full := by
  rw [full_eq]
  exact (Gen.zero M).compl

/-- The first forbidden composite detects a member of x missing from y.
The second detects a member of y missing from x. -/
theorem diag_eq (h : Separates M) :
    diag = nor (comp (flipR M) (neg M)) (comp (neg (flipR M)) M) := by
  apply rel_ext
  intro x y
  constructor
  · rintro (e : x = y)
    subst y
    rintro (⟨z,p,q⟩ | ⟨z,p,q⟩)
    · exact q p
    · exact p q
  · intro k
    apply h
    intro z
    constructor
    · intro p
      apply Classical.byContradiction
      intro q
      exact k (.inl ⟨z,p,q⟩)
    · intro q
      apply Classical.byContradiction
      intro p
      exact k (.inr ⟨z,p,q⟩)

theorem Gen.idMem (h : Separates M) : Gen M diag := by
  rw [diag_eq h]
  exact .gate (.mul .back Gen.base.compl) (.mul Gen.back.compl .base)

theorem right_diag (R : Rel A) : comp R diag = R := by
  apply rel_ext
  intro x y
  exact ⟨fun ⟨z,h,e⟩ => (show z = y from e) ▸ h, fun h => ⟨y,h,rfl⟩⟩

theorem below_eq (h : Below R S) : meet R S = R :=
  rel_ext fun x y => ⟨And.left, fun p => ⟨p, h x y p⟩⟩

namespace Actor
variable (J : Actor M)

/-- Congruence is extensional even when the two derivations differ. -/
theorem congrAct (r : Gen M R) (s : Gen M S) (e : R = S) : J.act r = J.act s := by
  subst S
  rfl

theorem map_neg (r : Gen M R) : J.act r.compl = neg (J.act r) := by
  rw [J.congrAct r.compl (r.gate r) (neg_eq R), J.gate, neg_eq]
theorem map_join (r : Gen M R) (s : Gen M S) :
    J.act (r.union s) = joinR (J.act r) (J.act s) := by
  rw [J.congrAct (r.union s) (r.gate s).compl (join_eq R S), J.map_neg (r.gate s), J.gate r s, join_eq]
theorem map_meet (r : Gen M R) (s : Gen M S) :
    J.act (r.inter s) = meet (J.act r) (J.act s) := by
  rw [J.congrAct (r.inter s) (r.compl.gate s.compl) (meet_eq R S),
    J.gate r.compl s.compl, J.map_neg r, J.map_neg s, meet_eq]
theorem map_empty : J.act (Gen.zero M) = empty := by
  rw [J.congrAct (Gen.zero M) (.gate .base Gen.base.compl) (empty_eq M),
    J.gate .base Gen.base.compl, J.map_neg .base, ← empty_eq]
theorem map_full : J.act (Gen.one M) = full := by
  rw [J.congrAct (Gen.one M) (Gen.zero M).compl full_eq, J.map_neg (Gen.zero M), J.map_empty, full_eq]
theorem monotone (r : Gen M R) (s : Gen M S) (h : Below R S) :
    Below (J.act r) (J.act s) := by
  have e := J.congrAct (r.inter s) r (below_eq h)
  rw [J.map_meet r s] at e
  intro x y p
  have q : meet (J.act r) (J.act s) x y := by rw [e]; exact p
  exact q.2

theorem right_unit (h : Separates M) (r : Gen M R) :
    comp (J.act r) (J.act (.idMem h)) = J.act r := by
  rw [← J.mul]
  exact J.congrAct _ _ (right_diag R)

/-- No transpose preservation or inclusion of the true diagonal in the
image of the diagonal is assumed. -/
theorem fixes_diag (h : Separates M) : J.act (.idMem h) = diag := by
  have pos := J.right_unit h .base
  have negs := J.right_unit h Gen.base.compl
  have tot := J.right_unit h (Gen.one M)
  rw [J.fixed] at pos
  rw [J.map_neg .base, J.fixed] at negs
  rw [J.map_full] at tot
  have sub : Below (J.act (.idMem h)) diag := by
    intro x y p
    apply h
    intro z
    constructor
    · intro k
      have t : comp M (J.act (.idMem h)) z y := ⟨x,k,p⟩
      rw [pos] at t
      exact t
    · intro k
      apply Classical.byContradiction
      intro n
      have t : comp (neg M) (J.act (.idMem h)) z y := ⟨x,n,p⟩
      rw [negs] at t
      exact t k
  apply rel_ext
  intro x y
  refine ⟨sub x y, ?_⟩
  rintro (e : x = y)
  subst y
  have t : comp full (J.act (.idMem h)) x x := by rw [tot]; trivial
  obtain ⟨z,_,p⟩ := t
  have ez : z = x := sub z x p
  subst z
  exact p

theorem map_forbidden (h : Separates M) (r : Gen M R) (s : Gen M S)
    (f : ∀ x y, R x y → S y x → False) :
    ∀ x y, J.act r x y → J.act s y x → False := by
  have e : meet diag (comp R S) = empty := by
    apply rel_ext
    intro x y
    constructor
    · rintro ⟨(p : x = y),z,k,l⟩
      subst y
      exact f x z k l
    · intro n
      exact False.elim n
  have t := J.congrAct ((Gen.idMem h).inter (r.mul s)) (Gen.zero M) e
  rw [J.map_meet (.idMem h) (r.mul s), J.fixes_diag h, J.mul r s, J.map_empty] at t
  intro x y p q
  have k : meet diag (comp (J.act r) (J.act s)) x x := ⟨rfl,y,p,q⟩
  rw [t] at k
  exact k

theorem map_flip (h : Separates M) (r : Gen M R) :
    J.act r.rev = flipR (J.act r) := by
  have a := J.map_forbidden h r.rev r.compl (fun _ _ p n => n p)
  have b := J.map_forbidden h r.rev.compl r (fun _ _ n p => n p)
  rw [J.map_neg r] at a
  rw [J.map_neg r.rev] at b
  apply rel_ext
  intro x y
  exact ⟨fun p => Classical.byContradiction (a x y p),
    fun q => Classical.byContradiction fun n => b x y n q⟩

theorem fixes_back (h : Separates M) : J.act .back = flipR M := by
  have e := J.map_flip h .base
  rw [J.fixed] at e
  exact e

theorem map_inhabited (r : Gen M R) (p : ∃ x y, R x y) :
    ∃ x y, J.act r x y := by
  obtain ⟨x,y,k⟩ := p
  have e : comp (comp full R) full = full :=
    rel_ext fun _ _ => ⟨fun _ => trivial, fun _ => ⟨y,⟨x,trivial,k⟩,trivial⟩⟩
  have t := J.congrAct (((Gen.one M).mul r).mul (.one M)) (.one M) e
  rw [J.mul ((Gen.one M).mul r) (.one M), J.mul (.one M) r, J.map_full] at t
  have q : comp (comp full (J.act r)) full x y := by rw [t]; trivial
  obtain ⟨b,⟨a,_,k'⟩,_⟩ := q
  exact ⟨a,b,k'⟩

theorem map_inhabited_iff (r : Gen M R) :
    (∃ x y, J.act r x y) ↔ (∃ x y, R x y) := by
  refine ⟨?_, J.map_inhabited r⟩
  rintro ⟨x,y,p⟩
  apply Classical.byContradiction
  intro n
  have e : R = empty :=
    rel_ext fun a b => ⟨fun k => n ⟨a,b,k⟩, fun k => False.elim k⟩
  rw [J.congrAct r (.zero M) e, J.map_empty] at p
  exact p

/-- A point stays a point. Its label may move. -/
theorem map_atom (h : Separates M) (x : A) :
    ∃ a, J.act (.atom x) = point a := by
  have sub := J.monotone (.atom x) (.idMem h) (fun _ _ p => p.1.trans p.2.symm)
  rw [J.fixes_diag h] at sub
  have small : Below (comp (comp (point x) full) (point x)) (point x) := by
    rintro u v ⟨_,⟨_,p,_⟩,q⟩
    exact ⟨p.1,q.2⟩
  have cross := J.monotone (((Gen.atom x).mul (.one M)).mul (.atom x)) (.atom x) small
  rw [J.mul ((Gen.atom x).mul (.one M)) (.atom x),
    J.mul (.atom x) (.one M), J.map_full] at cross
  obtain ⟨a,b,p⟩ := J.map_inhabited (.atom x) ⟨x,x,rfl,rfl⟩
  have e : a = b := sub a b p
  subst b
  refine ⟨a,rel_ext ?_⟩
  intro u v
  constructor
  · intro k
    have ua : u = a := sub u a (cross u a ⟨a,⟨v,k,trivial⟩,p⟩)
    have uv : u = v := sub u v k
    exact ⟨ua,uv.symm.trans ua⟩
  · rintro ⟨rfl,rfl⟩
    exact p

noncomputable def embedding (h : Separates M) (x : A) : A :=
  Classical.choose (J.map_atom h x)

theorem on_atom (h : Separates M) (x : A) :
    J.act (.atom x) = point (J.embedding h x) :=
  Classical.choose_spec (J.map_atom h x)

theorem test_entry (R : Rel A) (x y : A) :
    (∃ u v, comp (comp (point x) R) (point y) u v) ↔ R x y := by
  constructor
  · rintro ⟨_,_,b,⟨a,pa,k⟩,pb⟩
    rw [pa.2,pb.1] at k
    exact k
  · intro k
    exact ⟨x,y,y,⟨x,⟨rfl,rfl⟩,k⟩,rfl,rfl⟩

/-- Entry preservation and reflection for every relation in the domain. -/
theorem at_embedding (h : Separates M) (r : Gen M R) (x y : A) :
    J.act r (J.embedding h x) (J.embedding h y) ↔ R x y := by
  have t := J.map_inhabited_iff (((Gen.atom x).mul r).mul (.atom y))
  rw [J.mul ((Gen.atom x).mul r) (.atom y), J.mul (.atom x) r,
    J.on_atom h x, J.on_atom h y, test_entry, test_entry] at t
  exact t

theorem preserves_M (h : Separates M) (x y : A) :
    M (J.embedding h x) (J.embedding h y) ↔ M x y := by
  have t := J.at_embedding h .base x y
  rw [J.fixed] at t
  exact t

theorem injective (h : Separates M) : Function.Injective (J.embedding h) := by
  intro x y
  have t := J.at_embedding h (.idMem h) x y
  rw [J.fixes_diag h] at t
  exact t.mp

theorem faithful (h : Separates M) (r : Gen M R) (s : Gen M S)
    (e : J.act r = J.act s) : R = S := by
  apply rel_ext
  intro x y
  rw [← J.at_embedding h r, ← J.at_embedding h s, e]

theorem nontrivial_embedding (h : Separates M)
    (p : ∃ R, ∃ r : Gen M R, J.act r ≠ R) : ∃ x, J.embedding h x ≠ x := by
  obtain ⟨R,r,k⟩ := p
  apply Classical.byContradiction
  intro n
  have e : ∀ x, J.embedding h x = x :=
    fun x => Classical.byContradiction fun q => n ⟨x,q⟩
  apply k
  apply rel_ext
  intro x y
  have t := J.at_embedding h r x y
  rw [e x,e y] at t
  exact t

end Actor

/- Supports are pointwise stabiliser conditions. The equivariance proofs
   work for arbitrary families of transformations, hence also for actions.
   No assertion that every smooth element has finite support is needed. -/
namespace Support

variable {G : Type v} {X Y : Type w}
variable {Ω : Type u}

def Fixes (perm : G → Ω → Ω) (g : G) (S : Ω → Prop) : Prop :=
  ∀ a, S a → perm g a = a

def Supported (perm : G → Ω → Ω) (act : G → X → X) (S : Ω → Prop) (x : X) : Prop :=
  ∀ g, Fixes perm g S → act g x = x

def FiniteSupport (perm : G → Ω → Ω) (act : G → X → X) (x : X) : Prop :=
  ∃ L : List Ω, Supported perm act (fun a => a ∈ L) x

variable {perm : G → Ω → Ω} {act : G → X → X} {act' : G → Y → Y}
variable {T : Ω → Prop} {x : X} {f : X → Y}

theorem equivariant (hf : ∀ g y, f (act g y) = act' g (f y))
    (hs : Supported perm act T x) : Supported perm act' T (f x) := by
  intro g hg
  rw [← hf g x, hs g hg]

theorem reflected (hf : ∀ g y, f (act g y) = act' g (f y))
    (hi : Function.Injective f) (hs : Supported perm act' T (f x)) :
    Supported perm act T x := by
  intro g hg
  exact hi ((hf g x).trans (hs g hg))

theorem finite_equivariant (hf : ∀ g y, f (act g y) = act' g (f y))
    (hs : FiniteSupport perm act x) : FiniteSupport perm act' (f x) := by
  obtain ⟨L,hL⟩ := hs
  exact ⟨L,equivariant hf hL⟩

/-- A joint action by permutations on a relation. -/
def Invariant (p : A → A) (R : Rel A) : Prop := ∀ x y, R (p x) (p y) ↔ R x y

theorem nor_invariant {p : A → A} (r : Invariant p R) (s : Invariant p S) :
    Invariant p (nor R S) := by
  intro x y
  unfold nor
  rw [r x y, s x y]

theorem comp_invariant {p : A → A} (onto : Function.Surjective p)
    (r : Invariant p R) (s : Invariant p S) : Invariant p (comp R S) := by
  intro x y
  constructor
  · rintro ⟨z,k,l⟩
    obtain ⟨w,rfl⟩ := onto z
    exact ⟨w,(r x w).mp k,(s w y).mp l⟩
  · rintro ⟨w,k,l⟩
    exact ⟨p w,(r x w).mpr k,(s w y).mpr l⟩

/-- Finitely many point labels suffice for invariance under bijections
preserving the base relation. For a rigid base this test is vacuous. -/
theorem term_support (r : Gen M R) :
    ∃ L : List A, ∀ p : A → A, Function.Injective p → Function.Surjective p →
      Invariant p M → (∀ a, a ∈ L → p a = a) → Invariant p R := by
  induction r with
  | base => exact ⟨[], fun _ _ _ h _ => h⟩
  | back => exact ⟨[], fun _ _ _ h _ x y => h y x⟩
  | atom a =>
    refine ⟨[a],?_⟩
    intro p hi _ _ ht u v
    have ea := ht a (List.mem_singleton.mpr rfl)
    exact ⟨fun e => ⟨hi (e.1.trans ea.symm),hi (e.2.trans ea.symm)⟩,
      fun e => ⟨(congrArg p e.1).trans ea,(congrArg p e.2).trans ea⟩⟩
  | gate _ _ ih ik =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨K,hK⟩ := ik
    refine ⟨L ++ K,?_⟩
    intro p hi ho hm ht
    exact nor_invariant
      (hL p hi ho hm fun a ha => ht a (List.mem_append.mpr (.inl ha)))
      (hK p hi ho hm fun a ha => ht a (List.mem_append.mpr (.inr ha)))
  | mul _ _ ih ik =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨K,hK⟩ := ik
    refine ⟨L ++ K,?_⟩
    intro p hi ho hm ht
    exact comp_invariant ho
      (hL p hi ho hm fun a ha => ht a (List.mem_append.mpr (.inl ha)))
      (hK p hi ho hm fun a ha => ht a (List.mem_append.mpr (.inr ha)))

end Support

/- Building fixed projections. A relation is fixed only if it belongs
   to the generated family and the actor sends it to itself. -/
def Fixed (J : Actor M) (R : Rel A) : Prop := ∃ r : Gen M R, J.act r = R
def graph (f : A → A) : Rel A := fun x y => f x = y
def sameColumn (R S : Rel A) : Rel A := fun x y => ∀ z, R z x ↔ S z y
def adjoin (M : Rel A) (a : A) : Rel A := fun x y => ∀ z, (z = x ∨ z = a) ↔ M z y
def single (M : Rel A) : Rel A := fun x y => ∀ z, z = x ↔ M z y

namespace Fixed
variable {J : Actor M}

theorem base (J : Actor M) : Fixed J M := ⟨.base,J.fixed⟩
theorem zero (J : Actor M) : Fixed J empty := ⟨.zero M,J.map_empty⟩
theorem one (J : Actor M) : Fixed J full := ⟨.one M,J.map_full⟩
theorem identity (J : Actor M) (h : Separates M) : Fixed J diag :=
  ⟨.idMem h,J.fixes_diag h⟩

theorem gate (r : Fixed J R) (s : Fixed J S) : Fixed J (nor R S) := by
  obtain ⟨u,hu⟩ := r
  obtain ⟨v,hv⟩ := s
  exact ⟨u.gate v, by rw [J.gate u v, hu, hv]⟩
theorem mul (r : Fixed J R) (s : Fixed J S) : Fixed J (comp R S) := by
  obtain ⟨u,hu⟩ := r
  obtain ⟨v,hv⟩ := s
  exact ⟨u.mul v, by rw [J.mul u v, hu, hv]⟩
theorem inter (r : Fixed J R) (s : Fixed J S) : Fixed J (meet R S) := by
  obtain ⟨u,hu⟩ := r
  obtain ⟨v,hv⟩ := s
  exact ⟨u.inter v, by rw [J.map_meet u v, hu, hv]⟩
theorem union (r : Fixed J R) (s : Fixed J S) : Fixed J (joinR R S) := by
  obtain ⟨u,hu⟩ := r
  obtain ⟨v,hv⟩ := s
  exact ⟨u.union v, by rw [J.map_join u v, hu, hv]⟩
theorem compl (r : Fixed J R) : Fixed J (neg R) := by
  rw [neg_eq]
  exact r.gate r
theorem rev (r : Fixed J R) (h : Separates M) : Fixed J (flipR R) := by
  obtain ⟨u,hu⟩ := r
  exact ⟨u.rev, by rw [J.map_flip h u,hu]⟩

theorem compare (r : Fixed J R) (s : Fixed J S) (h : Separates M) :
    Fixed J (sameColumn R S) := by
  have e : sameColumn R S =
      nor (comp (flipR R) (neg S)) (comp (neg (flipR R)) S) := by
    apply rel_ext
    intro x y
    constructor
    · intro t
      rintro (⟨z,p,q⟩ | ⟨z,p,q⟩)
      · exact q ((t z).mp p)
      · exact p ((t z).mpr q)
    · intro t z
      exact ⟨fun p => Classical.byContradiction fun n => t (.inl ⟨z,p,n⟩),
        fun q => Classical.byContradiction fun n => t (.inr ⟨z,n,q⟩)⟩
  rw [e]
  exact ((r.rev h).mul s.compl).gate ((r.rev h).compl.mul s)

theorem point_of_code (h : Separates M) (r : Fixed J R) {a : A}
    (c : ∀ z x, R z x ↔ M z a) : Fixed J (point a) := by
  have e : point a = meet diag (sameColumn R M) := by
    apply rel_ext
    intro u v
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,fun z => c z _⟩
    · rintro ⟨(p : u = v),q⟩
      have va := h v a fun z => (q z).symm.trans (c z u)
      exact ⟨p.trans va,va⟩
  rw [e]
  exact (identity J h).inter (r.compare (base J) h)

theorem empty_point (J : Actor M) (h : Separates M) {a : A}
    (ha : ∀ z, ¬ M z a) : Fixed J (point a) :=
  point_of_code h (zero J) fun z _ => ⟨False.elim,ha z⟩

theorem adjoin_fixed (h : Separates M) {a : A} (pa : Fixed J (point a)) :
    Fixed J (adjoin M a) := by
  have e : adjoin M a = sameColumn (joinR diag (comp (point a) full)) M := by
    apply rel_ext
    intro x y
    have t (z : A) : joinR diag (comp (point a) full) z x ↔ z = x ∨ z = a := by
      exact or_congr Iff.rfl ⟨fun ⟨_,p,_⟩ => p.1, fun p => ⟨a,⟨p,rfl⟩,trivial⟩⟩
    exact ⟨fun k z => (t z).trans (k z),fun k z => (t z).symm.trans (k z)⟩
  rw [e]
  exact ((identity J h).union (pa.mul (one J))).compare (base J) h

theorem single_fixed (J : Actor M) (h : Separates M) : Fixed J (single M) :=
  (identity J h).compare (base J) h

/-- A projection reads all z whose tag is a member of the coded tuple. -/
theorem projection (h : Separates M) {T : Rel A} (t : Fixed J T) {f : A → A}
    (spec : ∀ z x, M z (f x) ↔ comp T M z x) :
    Fixed J (graph f) := by
  have e : graph f = sameColumn (comp T M) M := by
    apply rel_ext
    intro x y
    constructor
    · rintro (p : f x = y)
      subst y
      exact fun z => (spec z x).symm
    · intro p
      exact h _ _ fun z => (spec z x).trans (p z)
  rw [e]
  exact (t.mul (base J)).compare (base J) h

/-- The tags are {z} and {{z},∅}. -/
theorem projections (J : Actor M) (h : Separates M) {a : A} (ha : ∀ z, ¬ M z a)
    {l r : A → A}
    (hl : ∀ z x, M z (l x) ↔ comp (single M) M z x)
    (hr : ∀ z x, M z (r x) ↔ comp (comp (single M) (adjoin M a)) M z x) :
    Fixed J (graph l) ∧ Fixed J (graph r) := by
  have s := single_fixed J h
  have b := adjoin_fixed h (empty_point J h ha)
  exact ⟨projection h s hl, projection h (s.mul b) hr⟩

theorem commutes (h : Separates M) {f : A → A} (pf : Fixed J (graph f)) (x : A) :
    f (J.embedding h x) = J.embedding h (f x) := by
  obtain ⟨r,e⟩ := pf
  have t := J.at_embedding h r x (f x)
  rw [e] at t
  exact t.mpr rfl

end Fixed

/- First order formulas with de Bruijn indices. Bound variable zero
   is the fresh witness. NOR and existential quantification suffice. -/
inductive Formula where
  | mem : Nat → Nat → Formula
  | eq : Nat → Nat → Formula
  | gate : Formula → Formula → Formula
  | ex : Formula → Formula

namespace Formula

def push (a : A) (v : Nat → A) : Nat → A
  | 0 => a
  | n + 1 => v n

def Sat (M : Rel A) : Formula → (Nat → A) → Prop
  | .mem i k, v => M (v i) (v k)
  | .eq i k, v => v i = v k
  | .gate p q, v => ¬ (Sat M p v ∨ Sat M q v)
  | .ex p, v => ∃ a, Sat M p (push a v)

def bound : Formula → Nat
  | .mem i k | .eq i k => max i k + 1
  | .gate p q => max p.bound q.bound
  | .ex p => p.bound - 1

theorem depends (p : Formula) {v w : Nat → A}
    (t : ∀ i, i < p.bound → v i = w i) : Sat M p v ↔ Sat M p w := by
  induction p generalizing v w with
  | mem i k =>
    simp only [bound] at t
    rw [Sat, Sat, t i (by omega), t k (by omega)]
  | eq i k =>
    simp only [bound] at t
    rw [Sat, Sat, t i (by omega), t k (by omega)]
  | gate p q ih ik =>
    simp only [bound] at t
    have a := ih (v := v) (w := w) fun i hi => t i (by omega)
    have b := ik (v := v) (w := w) fun i hi => t i (by omega)
    rw [Sat, Sat, a, b]
  | ex p ih =>
    simp only [bound] at t
    rw [Sat, Sat]
    apply exists_congr
    intro a
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ n => exact t n (by omega)

def coord (l r : A → A) : Nat → A → A
  | 0 => l
  | i + 1 => fun x => coord l r i (r x)

def env (l r : A → A) (x : A) : Nat → A := fun i => coord l r i x

def Joint (l r : A → A) : Prop := ∀ a b, ∃ x, l x = a ∧ r x = b

variable {l r : A → A} {J : Actor M}

theorem env_eq (l r : A → A) (x : A) :
    env l r x = push (l x) (env l r (r x)) := by
  funext i
  cases i <;> rfl

/-- An assignment only needs to be coded up to a given finite length. -/
theorem code (joint : Joint l r) (v : Nat → A) (n : Nat) :
    ∃ x, ∀ i, i < n → env l r x i = v i := by
  induction n generalizing v with
  | zero => exact ⟨v 0, fun _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (fun i => v (i+1))
    obtain ⟨x,hx,ex⟩ := joint (v 0) y
    refine ⟨x,?_⟩
    intro i hi
    rw [env_eq l r x,hx,ex]
    cases i with
    | zero => rfl
    | succ i => exact hy i (by omega)

theorem coord_fixed (pl : Fixed J (graph l)) (pr : Fixed J (graph r)) (i : Nat) :
    Fixed J (graph (coord l r i)) := by
  induction i with
  | zero => exact pl
  | succ i ih =>
    have e : graph (coord l r (i+1)) = comp (graph r) (graph (coord l r i)) := by
      apply rel_ext
      intro x y
      constructor
      · intro p
        exact ⟨r x,rfl,p⟩
      · rintro ⟨z,(hz : r x = z),k⟩
        subst z
        exact k
    rw [e]
    exact pr.mul ih

def truth (M : Rel A) (l r : A → A) (p : Formula) : Rel A :=
  fun x _ => Sat M p (env l r x)

theorem atomic_fixed (h : Separates M) {f g : A → A}
    (pf : Fixed J (graph f)) (pg : Fixed J (graph g)) (ps : Fixed J S) :
    Fixed J (fun x _ => S (f x) (g x)) := by
  have e : (fun x (_ : A) => S (f x) (g x)) =
      comp (meet diag (comp (comp (graph f) S) (flipR (graph g)))) full := by
    apply rel_ext
    intro x y
    constructor
    · intro p
      exact ⟨x,⟨rfl,g x,⟨f x,rfl,p⟩,rfl⟩,trivial⟩
    · rintro ⟨z,⟨(hz : x = z),b,⟨a,(ha : f x = a),p⟩,(hb : g z = b)⟩,_⟩
      subst z a b
      exact p
  rw [e]
  exact ((Fixed.identity J h).inter ((pf.mul ps).mul (pg.rev h))).mul (Fixed.one J)

/-- Compilation of a formula as a fixed relation whose rows encode truth.
The converse of the tail projection quantifies over all possible heads. -/
theorem truth_fixed (h : Separates M) (pl : Fixed J (graph l)) (pr : Fixed J (graph r))
    (joint : Joint l r) (p : Formula) : Fixed J (truth M l r p) := by
  induction p with
  | mem i k =>
    exact atomic_fixed h (coord_fixed pl pr i) (coord_fixed pl pr k) (Fixed.base J)
  | eq i k =>
    exact atomic_fixed h (coord_fixed pl pr i) (coord_fixed pl pr k) (Fixed.identity J h)
  | gate p q ih ik => exact ih.gate ik
  | ex p ih =>
    have e : truth M l r (.ex p) = comp (flipR (graph r)) (truth M l r p) := by
      apply rel_ext
      intro x y
      constructor
      · rintro ⟨a,k⟩
        obtain ⟨z,hz,ez⟩ := joint a x
        refine ⟨z,ez,?_⟩
        unfold truth
        rw [env_eq l r z,hz,ez]
        exact k
      · rintro ⟨z,(ez : r z = x),k⟩
        refine ⟨l z,?_⟩
        unfold truth at k
        rw [env_eq l r z,ez] at k
        exact k
    rw [e]
    exact (pr.rev h).mul ih

/-- First order elementarity in the language of one binary relation.
The valuation is arbitrary and need not have a single infinite code. -/
theorem elementary (h : Separates M) (pl : Fixed J (graph l)) (pr : Fixed J (graph r))
    (joint : Joint l r) (p : Formula) (v : Nat → A) :
    Sat M p (fun i => J.embedding h (v i)) ↔ Sat M p v := by
  obtain ⟨x,hx⟩ := code joint v p.bound
  obtain ⟨u,e⟩ := truth_fixed h pl pr joint p
  have t := J.at_embedding h u x x
  rw [e] at t
  unfold truth at t
  have k : ∀ i, i < p.bound → env l r (J.embedding h x) i = J.embedding h (v i) := by
    intro i hi
    exact (Fixed.commutes h (coord_fixed pl pr i) x).trans (congrArg (J.embedding h) (hx i hi))
  exact (depends (M := M) p k).symm.trans (t.trans (depends p hx))

end Formula

/- A purely relational specification of the pieces of the powerset
   hypothesis used for coding. Active points are exactly D for membership
   on P(D) with D transitive. Pair closure here means unordered pairs.
   They belong to D by transitivity applied to the Kuratowski pair. -/
def Active (M : Rel A) (x : A) : Prop := ∃ y, M x y

structure Carrier (M : Rel A) : Prop where
  sep : Separates M
  origin : ∃ a, Active M a ∧ ∀ z, ¬ M z a
  pairs : ∀ x y, Active M x → Active M y → ∃ u, Active M u ∧ adjoin M y x u
  subsets : ∀ T : A → Prop, (∀ z, T z → Active M z) → ∃ x, ∀ z, M z x ↔ T z

namespace Carrier

variable {a z w u v : A}

theorem single_inj (s : single M z u) (t : single M w u) : z = w :=
  (t z).mpr ((s z).mp rfl)

theorem nonempty_single (ha : ∀ z, ¬ M z a) (s : single M z u) : u ≠ a := by
  rintro rfl
  exact ha z ((s z).mp rfl)

theorem double_inj (ha : ∀ z, ¬ M z a)
    (s : comp (single M) (adjoin M a) z u) (t : comp (single M) (adjoin M a) w u) :
    z = w := by
  obtain ⟨b,sb,bu⟩ := s
  obtain ⟨c,tc,cu⟩ := t
  have bc : b = c := ((cu b).mpr ((bu b).mp (.inl rfl))).resolve_right (nonempty_single ha sb)
  subst c
  exact single_inj sb tc

theorem disjoint (ha : ∀ z, ¬ M z a) (s : single M z u)
    (t : comp (single M) (adjoin M a) w u) : False := by
  obtain ⟨b,tb,bu⟩ := t
  have bz := (s b).mpr ((bu b).mp (.inl rfl))
  have az := (s a).mpr ((bu a).mp (.inr rfl))
  exact nonempty_single ha tb (bz.trans az.symm)

theorem single_active (c : Carrier M) (hz : Active M z) :
    ∃ u, Active M u ∧ single M z u := by
  obtain ⟨b,hb,s⟩ := c.pairs z z hz hz
  exact ⟨b,hb,fun x => ⟨fun e => (s x).mp (.inl e),
    fun e => ((s x).mpr e).elim id id⟩⟩

theorem double_active (c : Carrier M) (ha : Active M a) (hz : Active M z) :
    ∃ u, Active M u ∧ comp (single M) (adjoin M a) z u := by
  obtain ⟨b,hb,s⟩ := c.single_active hz
  obtain ⟨u,hu,t⟩ := c.pairs b a hb ha
  exact ⟨u,hu,b,s,t⟩

theorem reader (c : Carrier M) {T : Rel A} (ht : ∀ z u, T z u → Active M z) :
    ∃ f : A → A, ∀ z x, M z (f x) ↔ comp T M z x := by
  have k (x : A) : ∃ y, ∀ z, M z y ↔ comp T M z x :=
    c.subsets (fun z => comp T M z x) fun z ⟨u,t,_⟩ => ht z u t
  exact ⟨fun x => Classical.choose (k x),fun z x => Classical.choose_spec (k x) z⟩

theorem joint (c : Carrier M) (ha : Active M a) (he : ∀ z, ¬ M z a)
    {l r : A → A}
    (hl : ∀ z x, M z (l x) ↔ comp (single M) M z x)
    (hr : ∀ z x, M z (r x) ↔ comp (comp (single M) (adjoin M a)) M z x) :
    Formula.Joint l r := by
  intro x y
  let T := comp (single M) (adjoin M a)
  let C := fun u => Active M u ∧
    ((∃ z, M z x ∧ single M z u) ∨ (∃ w, M w y ∧ T w u))
  obtain ⟨b,hb⟩ := c.subsets C fun _ k => k.1
  refine ⟨b,c.sep _ _ ?_,c.sep _ _ ?_⟩
  · intro z
    rw [hl]
    constructor
    · rintro ⟨u,s,k⟩
      rcases ((hb u).mp k).2 with ⟨w,p,t⟩ | ⟨w,_,t⟩
      · exact (single_inj s t).symm ▸ p
      · exact False.elim (disjoint he s t)
    · intro p
      obtain ⟨u,hu,s⟩ := c.single_active (z := z) ⟨x,p⟩
      exact ⟨u,s,(hb u).mpr ⟨hu,.inl ⟨z,p,s⟩⟩⟩
  · intro z
    rw [hr]
    constructor
    · rintro ⟨u,t,k⟩
      rcases ((hb u).mp k).2 with ⟨w,_,s⟩ | ⟨w,p,s⟩
      · exact False.elim (disjoint he s t)
      · exact (double_inj he t s).symm ▸ p
    · intro p
      obtain ⟨u,hu,t⟩ := c.double_active (z := z) ha ⟨y,p⟩
      exact ⟨u,t,(hb u).mpr ⟨hu,.inr ⟨z,p,t⟩⟩⟩

theorem fixed_pair (c : Carrier M) (J : Actor M) :
    ∃ l r, Fixed J (graph l) ∧ Fixed J (graph r) ∧ Formula.Joint l r := by
  obtain ⟨a,ha,he⟩ := c.origin
  have hs : ∀ z u, single M z u → Active M z := fun z u s => ⟨u,(s z).mp rfl⟩
  obtain ⟨l,hl⟩ := c.reader hs
  obtain ⟨r,hr⟩ := c.reader (T := comp (single M) (adjoin M a))
    fun z _ ⟨v,s,_⟩ => hs z v s
  obtain ⟨pl,pr⟩ := Fixed.projections J c.sep he hl hr
  exact ⟨l,r,pl,pr,c.joint ha he hl hr⟩

/-- From an actor and the relational carrier hypotheses to first order
elementarity. No action on arbitrary subsets of the square is invoked. -/
theorem elementary (c : Carrier M) (J : Actor M) (p : Formula) (v : Nat → A) :
    Formula.Sat M p (fun i => J.embedding c.sep (v i)) ↔ Formula.Sat M p v := by
  obtain ⟨_,_,pl,pr,joint⟩ := c.fixed_pair J
  exact Formula.elementary c.sep pl pr joint p v

end Carrier

namespace Actor
variable (J : Actor M)

/-- A finite carrier is presented by an exhaustive list with no repetitions.
The embedding then exhausts the carrier, even for cyclic base graphs. -/
theorem finite_onto (h : Separates M) (L : List A) (nd : L.Nodup) (all : ∀ a, a ∈ L) :
    Function.Surjective (J.embedding h) := by
  intro a
  have inj := J.injective h
  have good : (L.map (J.embedding h)).Nodup := by
    unfold List.Nodup at *
    apply List.pairwise_map.mpr
    exact nd.imp (fun ne e => ne (inj e))
  have ma : a ∈ L.map (J.embedding h) := by
    apply Classical.byContradiction
    intro no
    have large := List.nodup_cons.mpr ⟨no,good⟩
    have bad := large.length_le_of_subset (l₂ := L) (fun {b} _ => all b)
    simp at bad
    omega
  obtain ⟨b,_,hb⟩ := List.mem_map.mp ma
  exact ⟨b,hb⟩

theorem onto_rigidity (h : Separates M) (wf : WellFounded M)
    (onto : Function.Surjective (J.embedding h)) (r : Gen M R) : J.act r = R := by
  have fixedPoint (x : A) : J.embedding h x = x := by
    apply wf.induction x
    intro y ih
    apply h
    intro z
    constructor
    · intro p
      obtain ⟨w,rfl⟩ := onto z
      have t := (J.preserves_M h w y).mp p
      rw [ih w t]
      exact t
    · intro p
      have t := (J.preserves_M h z y).mpr p
      rw [ih z p] at t
      exact t
  apply rel_ext
  intro x y
  have t := J.at_embedding h r x y
  rw [fixedPoint x,fixedPoint y] at t
  exact t

theorem finite_rigidity (h : Separates M) (wf : WellFounded M)
    (L : List A) (nd : L.Nodup) (all : ∀ a, a ∈ L) (r : Gen M R) : J.act r = R :=
  J.onto_rigidity h wf (J.finite_onto h L nd all) r

end Actor
end TwoOp
