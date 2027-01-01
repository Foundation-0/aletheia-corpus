import UniversalDet.SearchTableRows

/-! Tables on the support as an instance of the finite search. No
reflection, forcing, or schedule axioms are included in this instance. -/
namespace UniversalDet.Search.Code.Small.Order
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M P R o Y B : Z} {δ : Ord}
    (a : Order M P R o Y) (b : Test M Y δ)

def data (B : Z) : Parameters :=
  ![a.support,Y,prod a.support a.names,prod a.support P,belowTable a.support R,
    prod a.support (openSets M P R),hitTable a.support,a.verdict b true,a.verdict b false,
    a.reading,sequences M Y,sequences M a.support,omegaZ,natZ 0,B,CountableIn M a.support]

theorem ground (hB : B ∈ M) : Ground M (a.data b B) := by
  have hu := a.support_mem
  have hp := a.base.order.conditions
  have hr := a.base.order.order
  have sub (s : Z) (h : s ∈ CountableIn M a.support) : s ⊆ a.support :=
    mem_powerset.mp (mem_inter.mp (mem_sep.mp h).1).1
  refine ⟨a.m,?_,a.letters,⟨rfl,rfl⟩,sequence_shape M Y,sequence_shape M a.support,
    sub⟩
  intro i
  fin_cases i
  · exact hu
  · exact a.inside
  · exact a.m.product hu a.names_mem
  · exact a.m.product hu hp
  · exact below_in a.m hu hr
  · exact a.m.product hu (openSets_in a.m hp hr)
  · exact hit_in a.m hu
  · exact a.verdict_in b true
  · exact a.verdict_in b false
  · exact a.reading_in
  · exact sequences_in a.m a.inside
  · exact sequences_in a.m hu
  · exact a.m.omega_mem
  · exact natZ_mem a.m 0
  · exact hB
  · exact countable_in a.m hu

theorem full (B : Z) : FullDomains M (a.data b B) := ⟨all_sequences,all_sequences⟩

variable (hB : B ∈ M)

theorem valid (r t : El a.support) :
    (tbl (a.ground b hB)).valid r t ↔ t.val ∈ a.names :=
  pair_mem_prod.trans (and_iff_right r.property)

theorem cond (r p : El a.support) :
    (tbl (a.ground b hB)).condition r p ↔ p.val ∈ P :=
  pair_mem_prod.trans (and_iff_right r.property)

theorem below (r p q : El a.support) :
    (tbl (a.ground b hB)).below r p q ↔ relates R p.val q.val :=
  below_iff r p q

theorem dense (r D : El a.support) :
    (tbl (a.ground b hB)).denseOpen r D ↔
      D.val ∈ M ∧ Dense (fun p => p ∈ P) (relates R) D.val :=
  pair_mem_prod.trans ((and_iff_right r.property).trans openSets_iff)

theorem hits (D p : El a.support) :
    (tbl (a.ground b hB)).hits D p ↔ p.val ∈ D.val :=
  hit_iff D p

theorem verdict_at (r t p : El a.support) (s : Bool) :
    (tbl (a.ground b hB)).verdict r t p s ↔
      t.val ∈ a.names ∧ p.val ∈ P ∧
      Forcing.forces M P R p.val (signed b.φ s) (b.args o t.val) := by
  cases s
  · exact a.verdict_iff b r false
  · exact a.verdict_iff b r true

theorem read_at (r t p : El a.support) (n : ℕ) (y : El Y) :
    (tbl (a.ground b hB)).reads r t p n y ↔
      t.val ∈ a.names ∧ p.val ∈ P ∧ Forcing.forces M P R p.val readForm
        ![t.val,Iteration.check o (natZ n),Iteration.check o y.val] :=
  a.reading_iff r n y

theorem laws : Laws (tbl (a.ground b hB)) := by
  constructor
  · intro r p h
    exact (a.below b hB _ _ _).mpr (a.base.reflexive ((a.cond b hB _ _).mp h))
  · intro r p q t h k
    exact (a.below b hB _ _ _).mpr
      (a.base.chain ((a.below b hB _ _ _).mp h) ((a.below b hB _ _ _).mp k))
  · intro r D p q h k e
    have hd := ((a.dense b hB _ _).mp h).2
    have l := (a.below b hB _ _ _).mp k
    exact (a.hits b hB _ _).mpr
      (hd.2.2 _ ((a.hits b hB _ _).mp e) _ (a.base.left l) l)
  · intro r t p q s k h
    obtain ⟨ht,_,force⟩ := (a.verdict_at b hB _ _ _ _).mp h
    have l := (a.below b hB _ _ _).mp k
    exact (a.verdict_at b hB _ _ _ _).mpr ⟨ht,a.base.left l,a.base.monotone l force⟩
  · intro r t p q n x k h
    obtain ⟨ht,_,force⟩ := (a.read_at b hB _ _ _ _ _).mp h
    have l := (a.below b hB _ _ _).mp k
    exact (a.read_at b hB _ _ _ _ _).mpr ⟨ht,a.base.left l,a.base.monotone l force⟩

def small (hP : P.rank < δ) (hR : R.rank < δ) (r : El a.support) :
    SmallOrder (a.ground b hB) δ r where
  P := P
  R := R
  poset := a.base.order
  smallP := hP
  smallR := hR
  subset := a.points
  cond := a.cond b hB r
  below := a.below b hB r
  code := fun _ hd h => ⟨a.dense_sub (openSets_iff.mpr ⟨hd,h⟩),
    (a.dense b hB r _).mpr ⟨hd,h⟩⟩
  hits := fun _ _ h => (a.hits b hB _ _).mp h

def traceG (g : Z) : Set (El a.support) := {p | p.val ∈ g}

theorem trace_eq {g : Z} (gen : Forcing.Generic M P R g) : filterZ (a.traceG g) = g := by
  ext p
  constructor
  · intro h
    obtain ⟨_,_,e⟩ := mem_sep.mp h
    exact e
  · intro hp
    exact (filterZ_mem _ (a.points (gen.cond _ hp))).mpr hp

theorem generic (r : El a.support) {g : Z} (gen : Forcing.Generic M P R g) :
    Generic (tbl (a.ground b hB)) r (a.traceG g) := by
  constructor
  · obtain ⟨p,h⟩ := gen.nonempty
    exact ⟨⟨p,a.points (gen.cond _ h)⟩,h⟩
  · exact fun _ h => (a.cond b hB _ _).mpr (gen.cond _ h)
  · exact fun _ h _ k l => gen.upward _ h _ ((a.cond b hB _ _).mp k)
      ((a.below b hB _ _ _).mp l)
  · intro p hp q hq
    obtain ⟨z,hz,le,re⟩ := gen.directed p.val hp q.val hq
    exact ⟨⟨z,a.points (gen.cond _ hz)⟩,hz,(a.below b hB _ _ _).mpr le,
      (a.below b hB _ _ _).mpr re⟩
  · intro D h
    obtain ⟨hd,k⟩ := (a.dense b hB _ _).mp h
    obtain ⟨p,hp,e⟩ := gen.meet D.val hd k
    exact ⟨⟨p,a.points (gen.cond _ hp)⟩,hp,(a.hits b hB _ _).mpr e⟩

end
end UniversalDet.Search.Code.Small.Order
