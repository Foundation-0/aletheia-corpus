import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.WellFounded

/-!
Guarded unions and the common literal extension invariant in §§3–4.

An entry of a graph name is a triple (forcing condition, argument, value).
A plan assigns one such name to each coordinate. All comparisons of plans
are on the actual evaluations at earlier prefixes. In particular no choice
of a representative descends through an uncountable list of equivalence
classes. The order convention throughout is that smaller means stronger.
-/

namespace UniversalDet.Iteration

universe i p x y

abbrev Graph (X : Type x) (Y : Type y) := Set (X × Y)
abbrev Label (P : Type p) (X : Type x) (Y : Type y) := Set (P × X × Y)
abbrev Plan (I : Type i) (P : Type p) (X : Type x) (Y : Type y) := I → Label P X Y

variable {I : Type i} {P : Type p} {X : Type x} {Y : Type y}

def Single (A : Graph X Y) : Prop :=
  ∀ x y z, (x,y) ∈ A → (x,z) ∈ A → y = z

def Agree (A B : Graph X Y) : Prop :=
  ∀ x y z, (x,y) ∈ A → (x,z) ∈ B → y = z

theorem Agree.flip {A B : Graph X Y} (h : Agree A B) : Agree B A :=
  fun x y z a b => (h x z y b a).symm

theorem Single.agree {A B C : Graph X Y} (h : Single C) (a : A ⊆ C) (b : B ⊆ C) :
    Agree A B := fun x y z u v => h x y z (a u) (b v)

def domain (A : Graph X Y) : Set X := {x | ∃ y, (x,y) ∈ A}

/-- Domain positions are ordinal pairs. Values are prefix names and
can denote new sets, so equality of values is tested after evaluation. -/
def eval (n : Label P X Y) (g : Set P) (value : Y → Y) : Graph X Y :=
  {e | ∃ a ∈ g, ∃ v, (a,e.1,v) ∈ n ∧ value v = e.2}

variable [LinearOrder I] [Preorder P]

structure FilterOn (g : Set P) : Prop where
  up : ∀ {a b}, a ∈ g → a ≤ b → b ∈ g
  meet : ∀ {a b}, a ∈ g → b ∈ g → ∃ t ∈ g, t ≤ a ∧ t ≤ b

/-- A guard and a target are ground conditions. The gate at b is checked
on the projected guard. A plan can be inspected on all raw prefixes. -/
structure Frame (I : Type i) (P : Type p) (X : Type x) (Y : Type y) where
  endPt : I
  worlds : Set (Set P)
  read : P → Plan I P X Y
  stem : I → Plan I P X Y → P
  value : I → Set P → Y → Y
  tokens : I → Set (X × Y)
  allowed : I → Set P → Graph X Y
  small : I → Set P → Set (Set X)
  native : I → Plan I P X Y → Prop

namespace Frame

variable (T : Frame I P X Y)

def proj (i : I) (p : P) := T.stem i (T.read p)

def entries (p : P) (i : I) (g : Set P) := eval (T.read p i) g (T.value i g)

def ok (j : I) (g : Set P) (A : Graph X Y) : Prop :=
  Single A ∧ A ⊆ T.allowed j g ∧ domain A ∈ T.small j g

def legal (k : I) (v : Plan I P X Y) : Prop :=
  ∀ j < k, ∀ g ∈ T.worlds, T.stem j v ∈ g → T.ok j g (eval (v j) g (T.value j g))

/-- Literal extension up to the cut k. -/
def extendsTo (k : I) (u v : Plan I P X Y) : Prop :=
  ∀ j < k, ∀ g ∈ T.worlds, T.stem j u ∈ g → eval (v j) g (T.value j g) ⊆ eval (u j) g (T.value j g)

/-- Include all admissible label pairs forced to occur with a valid graph.
Off the locus where the graph is valid this yields the empty graph. -/
def normal (j : I) (n : Label P X Y) : Label P X Y :=
  {e | T.proj j e.1 = e.1 ∧ e.2 ∈ T.tokens j ∧ ∀ g ∈ T.worlds, e.1 ∈ g →
    T.ok j g (eval n g (T.value j g)) ∧
    (e.2.1,T.value j g e.2.2) ∈ eval n g (T.value j g)}

omit [LinearOrder I] [Preorder P] in
theorem normal_subset {j : I} {n : Label P X Y} {g : Set P} (hg : g ∈ T.worlds) :
    eval (T.normal j n) g (T.value j g) ⊆ eval n g (T.value j g) := by
  rintro ⟨x,y⟩ ⟨a,ha,v,hv,he⟩
  change T.value j g v = y at he
  rw [← he]
  exact (hv.2.2 g hg ha).2

omit [LinearOrder I] [Preorder P] in
theorem normal_default {j : I} {n : Label P X Y} {g : Set P} (hg : g ∈ T.worlds)
    (hn : ¬ T.ok j g (eval n g (T.value j g))) :
    eval (T.normal j n) g (T.value j g) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨a,ha,_,hv,_⟩
  exact hn (hv.2.2 g hg ha).1

/-- Interface with the ground order. The two comparison rules are
the literal order definition on legal plans. The remaining cut rules
express restriction and the coding of those plans by conditions. -/
structure Presentation : Prop where
  filter : ∀ g ∈ T.worlds, FilterOn g
  through : ∀ p : P, ∃ g ∈ T.worlds, p ∈ g
  readNormal : ∀ p j, j < T.endPt → T.normal j (T.read p j) = T.read p j
  typed : ∀ {k v}, k ≤ T.endPt → T.native k v →
    ∀ j < k, ∀ a e, (a,e) ∈ v j → T.proj j a = a ∧ e ∈ T.tokens j
  decideValid : ∀ {k v}, k ≤ T.endPt → T.native k v →
    ∀ j < k, ∀ g ∈ T.worlds, T.ok j g (eval (v j) g (T.value j g)) →
      ∃ d ∈ g, T.proj j d = d ∧ ∀ w ∈ T.worlds, d ∈ w → T.ok j w (eval (v j) w (T.value j w))
  readLegal : ∀ p, T.legal T.endPt (T.read p)
  restrict : ∀ {j k : I} {u v : Plan I P X Y}, j ≤ k → k ≤ T.endPt →
    (∀ a < j, u a = v a) → T.stem j u = T.stem j v
  last : ∀ p, T.proj T.endPt p = p
  decode : ∀ {k v}, k ≤ T.endPt → T.native k v → T.legal k v →
    ∀ j < k, T.read (T.stem k v) j = T.normal j (v j)
  restrictNormal : ∀ {j k : I} {v : Plan I P X Y}, j ≤ k → k ≤ T.endPt →
    T.native k v → T.legal k v →
    T.proj j (T.stem k v) = T.stem j v
  proj_le : ∀ {k}, k ≤ T.endPt → ∀ p, p ≤ T.proj k p
  mono : ∀ {i k}, i ≤ k → k ≤ T.endPt → ∀ {p q : P}, p ≤ T.proj i q →
    T.proj k p ≤ T.proj i q
  realOrder : ∀ {k}, k ≤ T.endPt →
    ∀ p q, p ≤ T.proj k q ↔ T.extendsTo k (T.read p) (T.read q)
  readNative : ∀ {k}, k ≤ T.endPt → ∀ p, T.native k (T.read p)

theorem Presentation.readBound {T : Frame I P X Y} (A : T.Presentation)
    (p : P) (j : I) (hj : j < T.endPt) (a : P) (e : X × Y)
    (he : (a,e) ∈ T.read p j) : T.proj j a = a :=
  (A.typed le_rfl (A.readNative le_rfl p) j hj a e he).1

theorem normal_empty (A : T.Presentation) (j : I) :
    T.normal j ∅ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro e he
  obtain ⟨g,hg,ha⟩ := A.through e.1
  obtain ⟨_,_,_,hv,_⟩ := (he.2.2 g hg ha).2
  exact hv

theorem normal_eval (A : T.Presentation) {k j : I} {v : Plan I P X Y} (hk : k ≤ T.endPt)
    (hn : T.native k v) (hj : j < k) {g : Set P} (hg : g ∈ T.worlds)
    (hok : T.ok j g (eval (v j) g (T.value j g))) :
    eval (T.normal j (v j)) g (T.value j g) = eval (v j) g (T.value j g) := by
  apply Set.Subset.antisymm (T.normal_subset hg)
  rintro ⟨x,y⟩ ⟨a,ha,t,ht,he⟩
  obtain ⟨ha0,hxt⟩ := A.typed hk hn j hj a (x,t) ht
  obtain ⟨d,hd,hd0,hvalid⟩ := A.decideValid hk hn j hj g hg hok
  obtain ⟨c,hc,hca,hcd⟩ := (A.filter g hg).meet ha hd
  have hje := hj.le.trans hk
  have lower : ∀ r, c ≤ r → T.proj j r = r → T.proj j c ≤ r := by
    intro r hcr hfix
    rw [← hfix] at hcr ⊢
    exact A.mono le_rfl hje hcr
  have idempotent : T.proj j (T.proj j c) = T.proj j c :=
    A.restrictNormal le_rfl hje (A.readNative hje c)
      (fun i hi => A.readLegal c i (hi.trans_le hje))
  refine ⟨T.proj j c,(A.filter g hg).up hc (A.proj_le hje c),t,
    ⟨idempotent,hxt,?_⟩,he⟩
  intro w hw hcw
  exact ⟨hvalid w hw ((A.filter w hw).up hcw (lower d hcd hd0)),
    a,(A.filter w hw).up hcw (lower a hca ha0),t,ht,rfl⟩

/-- Recover comparisons against a raw plan from the literal order on
normalized ground conditions. Validity is needed only on its own cone. -/
theorem Presentation.order {T : Frame I P X Y} (A : T.Presentation)
    {k : I} {v : Plan I P X Y} (hk : k ≤ T.endPt)
    (hn : T.native k v) (hl : T.legal k v) (p : P) :
    p ≤ T.stem k v ↔ T.extendsTo k (T.read p) v := by
  have h := A.realOrder hk p (T.stem k v)
  rw [A.restrictNormal le_rfl hk hn hl] at h
  constructor
  · intro hle j hj g hg hp
    have h1 := h.mp hle j hj g hg hp
    have hproj := A.mono le_rfl (hj.le.trans hk)
      (show p ≤ T.proj j (T.stem k v) from hle.trans (A.proj_le (hj.le.trans hk) _))
    rw [A.restrictNormal hj.le hk hn hl] at hproj
    have hv := hl j hj g hg ((A.filter g hg).up hp hproj)
    rw [A.decode hk hn hl j hj,T.normal_eval A hk hn hj hg hv] at h1
    exact h1
  · intro he
    apply h.mpr
    intro j hj g hg hp
    rw [A.decode hk hn hl j hj]
    exact Set.Subset.trans (T.normal_subset hg) (he j hj g hg hp)

/-- Table entries (s,p) say to include p when the b-projection of s is
in the generic. No generic list of ground conditions is used as a name. -/
def active (b : I) (F : Set (P × P)) (g : Set P) : Set P :=
  {p | ∃ s, (s,p) ∈ F ∧ T.proj b s ∈ g}

def guarded (b : I) (F : Set (P × P)) (j : I) : Label P X Y :=
  {e | T.proj j e.1 = e.1 ∧ ∃ s p, (s,p) ∈ F ∧ e.1 ≤ T.proj b s ∧
    ∃ a, (a,e.2) ∈ T.read p j ∧ e.1 ≤ a}

theorem eval_guarded (A : T.Presentation) {b j : I} (hb : b ≤ j) (hj : j < T.endPt) {F : Set (P × P)} {g : Set P} (hg : FilterOn g)
    {e : X × Y} :
    e ∈ eval (T.guarded b F j) g (T.value j g) ↔ ∃ p ∈ T.active b F g, e ∈ T.entries p j g := by
  constructor
  · rintro ⟨r,hr,v,⟨_,s,p,hsp,hs,a,ha,hra⟩,eq⟩
    exact ⟨p,⟨s,hsp,hg.up hr hs⟩,a,hg.up hr hra,v,ha,eq⟩
  · rintro ⟨p,⟨s,hsp,hs⟩,a,ha,v,hv,eq⟩
    obtain ⟨t,ht,hts,hta⟩ := hg.meet hs ha
    have fix : T.proj j (T.proj j t) = T.proj j t :=
      A.restrictNormal le_rfl hj.le (A.readNative hj.le t)
        (fun i hi => A.readLegal t i (hi.trans hj))
    have hta' : T.proj j t ≤ a := by
      have hfix := A.readBound p j hj a (e.1,v) hv
      rw [← hfix] at hta ⊢
      exact A.mono le_rfl hj.le hta
    exact ⟨T.proj j t,hg.up ht (A.proj_le hj.le t),v,⟨fix,
      s,p,hsp,A.mono hb hj.le hts,a,hv,hta'⟩,eq⟩

theorem guarded_domain (A : T.Presentation) {b j : I} (hb : b ≤ j) (hj : j < T.endPt) {F : Set (P × P)} {g : Set P} (hg : FilterOn g) :
    domain (eval (T.guarded b F j) g (T.value j g)) =
      ⋃ p ∈ T.active b F g, domain (T.entries p j g) := by
  ext a
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨p,hp,he⟩ := (T.eval_guarded A hb hj hg).mp hv
    exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,v,he⟩⟩
  · intro ha
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp ha
    obtain ⟨hap,v,hv⟩ := Set.mem_iUnion.mp hp
    exact ⟨v,(T.eval_guarded A hb hj hg).mpr ⟨p,hap,hv⟩⟩

/-- q is the named prefix. At a master condition q is the top and b
is the old cut. The empty interval in the images is handled by the
table itself. -/
def merge (b : I) (q : P) (F : Set (P × P)) : Plan I P X Y :=
  fun j => if j < b then T.read q j else T.guarded b F j

theorem merge_support {b j : I} {q : P} {F : Set (P × P)}
    (hb : b ≤ j) (he : (T.merge b q F j).Nonempty) :
    ∃ s p, (s,p) ∈ F ∧ (T.read p j).Nonempty := by
  rw [merge,ite_eq_right (not_lt_of_ge hb)] at he
  obtain ⟨e,_,s,p,hsp,_,a,ha,_⟩ := he
  exact ⟨s,p,hsp,_,ha⟩

theorem gap {b j : I} {q : P} {F : Set (P × P)} (hb : b ≤ j)
    (absent : ∀ s p, (s,p) ∈ F → T.read p j = ∅) :
    T.merge b q F j = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro e he
  obtain ⟨s,p,hsp,i,hi⟩ := T.merge_support hb ⟨e,he⟩
  rw [absent s p hsp] at hi
  exact hi

variable {T} (A : T.Presentation)
include A

theorem concrete_order {k : I} (hk : k ≤ T.endPt) (a p : P) :
    a ≤ T.proj k p ↔ T.extendsTo k (T.read a) (T.read p) :=
  A.order hk (A.readNative hk p) (fun j hj => A.readLegal p j (hj.trans_le hk)) a

/-- If a condition extends a legal prefix of a plan, it extends each
earlier prefix as well. -/
theorem earlier {j k : I} {v : Plan I P X Y} (hjk : j ≤ k) (hk : k ≤ T.endPt)
    (hn : T.native j v) (hl : T.legal j v) {a : P} (ha : a ≤ T.stem k v)
    (hnk : T.native k v) (hlk : T.legal k v) : a ≤ T.stem j v := by
  apply (A.order (hjk.trans hk) hn hl a).mpr
  intro i hi
  exact (A.order hk hnk hlk a).mp ha i (hi.trans_le hjk)

theorem initial {b : I} {q : P} {F : Set (P × P)} {k : I} (hk : k ≤ b)
    (hb : b ≤ T.endPt) :
    T.stem k (T.merge b q F) = T.proj k q := by
  apply A.restrict hk hb
  intro a ha
  exact ite_eq_left (ha.trans_le hk)

/-- The common invariant for quotients and masters. Any actual
refinement witnessing a particular gate extends that target literally.
The calculation applies at successor and limit cuts alike. -/
theorem literal {b k : I} {q s p a : P} {F : Set (P × P)}
    (hb : b ≤ T.endPt) (hk : k ≤ T.endPt)
    (hn : T.native k (T.merge b q F)) (hl : T.legal k (T.merge b q F))
    (tag : (s,p) ∈ F) (base : T.proj b s ≤ T.proj b p)
    (ha : a ≤ T.stem k (T.merge b q F)) (hs : a ≤ T.proj b s) :
    a ≤ T.proj k p := by
  apply (concrete_order A hk a p).mpr
  intro j hj g hg hag
  by_cases hjb : j < b
  · exact (concrete_order A hb a p).mp (hs.trans base) j hjb g hg hag
  · have hs' := A.mono (le_of_not_gt hjb) (hj.le.trans hk) hs
    have hsMem := (A.filter _ hg).up hag hs'
    have hu := (A.order hk hn hl a).mp ha j hj g hg hag
    rw [merge,ite_eq_right hjb] at hu
    intro e he
    exact hu ((T.eval_guarded A (le_of_not_gt hjb) (hj.trans_le hk) (A.filter _ hg)).mpr ⟨p,⟨s,tag,hsMem⟩,he⟩)

theorem hits {b k : I} {q p : P} {F : Set (P × P)} {g : Set P}
    (hb : b ≤ T.endPt) (hk : k ≤ T.endPt)
    (hn : T.native k (T.merge b q F)) (hl : T.legal k (T.merge b q F))
    (base : ∀ s p, (s,p) ∈ F → T.proj b s ≤ T.proj b p)
    (hg : g ∈ T.worlds) (hr : T.stem k (T.merge b q F) ∈ g)
    (hp : p ∈ T.active b F g) : T.proj k p ∈ g := by
  obtain ⟨s,hs,hsg⟩ := hp
  obtain ⟨a,hag,ha,has⟩ := (A.filter _ hg).meet hr hsg
  exact (A.filter _ hg).up hag (literal A hb hk hn hl hs (base s p hs) ha has)

/-- A directed family of active conditions is compatible at k once
all its k-prefixes are in the filter. -/
theorem directed_agree {k : I} {g : Set P} {U : Set P}
    (hk : k < T.endPt) (hg : g ∈ T.worlds)
    (inG : ∀ p ∈ U, T.proj k p ∈ g)
    (dir : ∀ p ∈ U, ∀ r ∈ U, ∃ t ∈ U, t ≤ p ∧ t ≤ r) :
    ∀ p ∈ U, ∀ r ∈ U, Agree (T.entries p k g) (T.entries r k g) := by
  intro p hp r hr
  obtain ⟨t,ht,htp,htr⟩ := dir p hp r hr
  have sub : ∀ a : P, t ≤ a → T.entries a k g ⊆ T.entries t k g := by
    intro a ha
    have ha' : t ≤ T.proj T.endPt a := (A.last a).symm ▸ ha
    exact (concrete_order A le_rfl t a).mp ha' k hk g hg (inG t ht)
  exact (A.readLegal t k hk g hg (inG t ht)).1.agree (sub p htp) (sub r htr)

/-- Induction over all coordinates. No comparison at a limit is inferred
from a list of statements of generic membership. The literal invariant
is invoked at that cut on every active entry. -/
theorem merge_legal [WellFoundedLT I] {b : I} {q : P} {F : Set (P × P)}
    (hb : b ≤ T.endPt)
    (raw : ∀ j ≤ T.endPt, T.native j (T.merge b q F))
    (base : ∀ s p, (s,p) ∈ F → T.proj b s ≤ T.proj b p)
    (compat : ∀ j, b ≤ j → j < T.endPt → ∀ g ∈ T.worlds,
      T.stem j (T.merge b q F) ∈ g →
      T.legal j (T.merge b q F) →
      (∀ p ∈ T.active b F g, T.proj j p ∈ g) →
      ∀ p ∈ T.active b F g, ∀ r ∈ T.active b F g, Agree (T.entries p j g) (T.entries r j g))
    (size : ∀ j, b ≤ j → j < T.endPt → ∀ g ∈ T.worlds,
      T.stem j (T.merge b q F) ∈ g →
      T.legal j (T.merge b q F) →
      (∀ p ∈ T.active b F g, domain (T.entries p j g) ∈ T.small j g) →
      (⋃ p ∈ T.active b F g, domain (T.entries p j g)) ∈ T.small j g) :
    T.legal T.endPt (T.merge b q F) := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj g hg hr
    by_cases hjb : j < b
    · rw [initial A hjb.le hb] at hr
      rw [merge,ite_eq_left hjb]
      exact A.readLegal q j hj g hg hr
    have prior : T.legal j (T.merge b q F) := fun i hi => ih i hi (hi.trans hj)
    have hit : ∀ p ∈ T.active b F g, T.proj j p ∈ g :=
      fun _ hp => hits A hb hj.le (raw j hj.le) prior base hg hr hp
    have present : ∀ p ∈ T.active b F g, T.ok j g (T.entries p j g) :=
      fun p hp => A.readLegal p j hj g hg (hit p hp)
    have compat' := compat j (le_of_not_gt hjb) hj g hg hr prior hit
    rw [merge,ite_eq_right hjb]
    refine ⟨?_,?_,?_⟩
    · intro x y z hxy hxz
      obtain ⟨p,hp,hxy'⟩ := (T.eval_guarded A (le_of_not_gt hjb) hj (A.filter g hg)).mp hxy
      obtain ⟨r,hrr,hxz'⟩ := (T.eval_guarded A (le_of_not_gt hjb) hj (A.filter g hg)).mp hxz
      exact compat' p hp r hrr x y z hxy' hxz'
    · intro e he
      obtain ⟨p,hp,he'⟩ := (T.eval_guarded A (le_of_not_gt hjb) hj (A.filter g hg)).mp he
      exact (present p hp).2.1 he'
    · rw [T.guarded_domain A (le_of_not_gt hjb) hj (A.filter g hg)]
      exact size j (le_of_not_gt hjb) hj g hg hr prior (fun p hp => (present p hp).2.2)

/-- Restriction of the actual code of a legal assembled condition. -/
theorem cut_code {v : Plan I P X Y} (hm : T.native T.endPt v) (hl : T.legal T.endPt v)
    {j : I} (hj : j ≤ T.endPt) :
    T.proj j (T.stem T.endPt v) = T.stem j v :=
  A.restrictNormal hj le_rfl hm hl

/-- A master from a graph on guards. Smallness of the union of the
wellordered domains is a separate cardinal calculation. -/
theorem master [WellFoundedLT I] {b : I} {q : P} {F : Set (P × P)}
    (hb : b ≤ T.endPt)
    (raw : ∀ j ≤ T.endPt, T.native j (T.merge b q F))
    (base : ∀ s p, (s,p) ∈ F → T.proj b s ≤ T.proj b p)
    (dir : ∀ g ∈ T.worlds, ∀ p ∈ T.active b F g, ∀ r ∈ T.active b F g,
      ∃ t ∈ T.active b F g, t ≤ p ∧ t ≤ r)
    (size : ∀ j, b ≤ j → j < T.endPt → ∀ g ∈ T.worlds,
      T.stem j (T.merge b q F) ∈ g →
      (∀ p ∈ T.active b F g, domain (T.entries p j g) ∈ T.small j g) →
      (⋃ p ∈ T.active b F g, domain (T.entries p j g)) ∈ T.small j g) :
    ∃ m : P, T.proj b m = T.proj b q ∧
      (∀ j < T.endPt, T.read m j = T.normal j (T.merge b q F j)) ∧
      ∀ g ∈ T.worlds, m ∈ g → ∀ p ∈ T.active b F g, p ∈ g := by
  have hc := merge_legal A hb raw base
    (fun _ _ hj g hg _ _ hit => directed_agree A hj hg hit (dir g hg))
    (fun j hbj hj g hg hr _ => size j hbj hj g hg hr)
  refine ⟨T.stem T.endPt (T.merge b q F),?_,A.decode le_rfl (raw _ le_rfl) hc,?_⟩
  · exact (cut_code A (raw _ le_rfl) hc hb).trans (initial A le_rfl hb)
  · intro g hg hm p hp
    have h := hits A hb le_rfl (raw _ le_rfl) hc base hg hm hp
    rwa [A.last] at h

/-- Directedness in the source generic passes through an order-preserving
graph, even if the graph is far from surjective. -/
theorem image_directed {b : I} (hb : b ≤ T.endPt)
    (φ : P → P) (hφ : ∀ s t, T.proj b s ≤ T.proj b t → φ s ≤ φ t)
    {g : Set P} (hg : g ∈ T.worlds) :
    let F := {e : P × P | φ e.1 = e.2}
    ∀ p ∈ T.active b F g, ∀ r ∈ T.active b F g,
      ∃ t ∈ T.active b F g, t ≤ p ∧ t ≤ r := by
  intro F p hp r hr
  obtain ⟨s,hs,hsg⟩ := hp
  obtain ⟨u,hu,hug⟩ := hr
  change φ s = p at hs
  change φ u = r at hu
  obtain ⟨v,hv,hvs,hvu⟩ := (A.filter g hg).meet hsg hug
  refine ⟨φ v,⟨v,rfl,(A.filter g hg).up hv (A.proj_le hb v)⟩,?_,?_⟩
  · rw [← hs]
    exact hφ _ _ (A.mono le_rfl hb hvs)
  · rw [← hu]
    exact hφ _ _ (A.mono le_rfl hb hvu)

end Frame
end UniversalDet.Iteration

