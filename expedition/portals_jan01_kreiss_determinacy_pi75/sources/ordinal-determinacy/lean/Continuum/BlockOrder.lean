import Continuum.BlockCondition
import UniversalDet.StageSupport
import UniversalDet.LimitAction

/- Adapted from UniversalDet.StageOrder for mixed row types. -/
namespace CanonicalContinuum.Flat.Block
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
variable {M H I p q P R x y : Z} {S : Series} {i b : Ord} {α : Type}

def Strong (M : Z) (S : Series) (i : Ord) (p q : Z) :=
  ∀ j < i, ∀ g, Generic M (S j).P (S j).R g → takeBelow j.toZFSet p ∈ g →
    Row.active (line j.toZFSet q) g ⊆ Row.active (line j.toZFSet p) g

structure Identifies (M : Z) (S : Series) (i : Ord) (P R : Z) : Prop where
  carrier : ∀ p, p ∈ P ↔ Condition M S i p
  rel : ∀ p q, relates R p q ↔ p ∈ P ∧ q ∈ P ∧ Strong M S i p q
  typed : R ⊆ prod P P

structure Prior (M : Z) (S : Series) (i : Ord) extends Background M S i where
  prev : ∀ j < i, Identifies M S j (S j).P (S j).R

theorem Prior.below (c : Prior M S i) (le : b ≤ i) : Prior M S b :=
  ⟨c.toBackground.below le,fun _ h => c.prev _ (h.trans_le le)⟩

theorem Prior.projects (c : Prior M S i) (h : Condition M S i p) (l : b < i) :
    takeBelow b.toZFSet p ∈ (S b).P :=
  ((c.prev b l).carrier _).mpr (h.take c.toBackground l.le)

def Compare (M H I p q : Z) :=
  ∀ j ∈ I, Over M H j fun P R _ _ _ => ∃ r ∈ M, IsSlice M j p r ∧
    ∃ L ∈ M, ∃ F ∈ M, Fiber M j p L ∧ Fiber M j q F ∧ Row.Extends M P R r L F

def OrderTest (M H I P R : Z) :=
  (∀ z ∈ R, ∃ p ∈ P, ∃ q ∈ P, z = pair p q) ∧
  ∀ p ∈ P, ∀ q ∈ P, pair p q ∈ R ↔ Compare M H I p q

def relation (M H I P : Z) := filterPairs (prod P P) (Compare M H I)

theorem compare_code (h i p q : α) :
    Expressible (fun W v => Compare W (v h) (v i) (v p) (v q)) := by
  unfold Compare
  apply Expressible.boundedAll
  openStage
  apply Expressible.bound
  apply Expressible.conj
  · unfold IsSlice; firstOrder
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · unfold Fiber; firstOrder
  apply Expressible.conj
  · unfold Fiber; firstOrder
  · apply Row.extends_code

theorem order_code (h i p r : α) :
    Expressible (fun W v => OrderTest W (v h) (v i) (v p) (v r)) := by
  unfold OrderTest
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.iff
  · apply Expressible.link
  · apply compare_code

theorem compare_iff (c : Prior M S i) (t : Table M S i H) (a : Condition M S i p)
    (d : Condition M S i q) : Compare M H i.toZFSet p q ↔ Strong M S i p q := by
  have m := c.model
  constructor
  · intro k j hj
    obtain ⟨r,_,er,L,hl,F,hf,l,f,v⟩ := (over_iff c.toBackground t hj _).mp
      (k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj))
    obtain rfl := (slice_iff m a.mem).mp er
    obtain rfl := (fiber_iff m a.mem hl).mp l
    obtain rfl := (fiber_iff m d.mem hf).mp f
    exact (Row.extends_iff (c.ctx _ hj) (c.projects a hj) hl hf (a.rows _ hj).1 (d.rows _ hj).1).mp v
  · intro k j hj
    obtain ⟨b,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
    have z := c.ordinal l.le
    have u := line_mem m z a.mem
    have v := line_mem m z d.mem
    exact (over_iff c.toBackground t l _).mpr
      ⟨_,take_mem m z a.mem,(slice_iff m a.mem).mpr rfl,_,u,_,v,
        (fiber_iff m a.mem u).mpr rfl,(fiber_iff m d.mem v).mpr rfl,
        (Row.extends_iff (c.ctx _ l) (c.projects a l) u v (a.rows _ l).1
          (d.rows _ l).1).mpr (k b l)⟩

theorem relation_mem (m : ModelsZF M) (hh : H ∈ M) (hi : I ∈ M) (hp : P ∈ M) :
    relation M H I P ∈ M := by
  let v := ![H,I]
  have hv : InModel M v := by intro a; fin_cases a; exact hh; exact hi
  let u := fun j : Fin 2 => some (some (some j))
  obtain ⟨φ,k⟩ := compare_code (u 0) (u 1) (some none) none
  have h := m.product hp hp
  apply m.filter h _ v hv φ
  intro a ha b hb z hz
  exact k M m.trans _ _ (((hv.cons (m.trans _ h hz)).cons ha).cons hb)

theorem order_iff :
    OrderTest M H I P R ↔ R = relation M H I P := by
  constructor
  · intro h
    ext z
    constructor
    · intro e
      obtain ⟨p,u,q,v,rfl⟩ := h.1 _ e
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,v⟩,(h.2 p u q v).mp e⟩
    · intro e
      unfold relation filterPairs at e
      obtain ⟨a,p,q,rfl,f⟩ := mem_sep.mp e
      obtain ⟨u,v⟩ := pair_mem_prod.mp a
      exact (h.2 p u q v).mpr f
  · rintro rfl
    constructor
    · intro z e
      unfold relation filterPairs at e
      exact mem_prod.mp (mem_sep.mp e).1
    · intro p u q v
      rw [relation,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨u,v⟩)]

theorem actual (c : Prior M S i) (t : Table M S i H) :
    Identifies M S i (carrier M H i.toZFSet) (relation M H i.toZFSet (carrier M H i.toZFSet)) := by
  refine ⟨fun _ => in_carrier c.toBackground t,?_,?_⟩
  · intro p q
    rw [relates,relation,pair_filterPairs,pair_mem_prod]
    constructor
    · rintro ⟨⟨x,y⟩,h⟩
      exact ⟨x,y,(compare_iff c t ((in_carrier c.toBackground t).mp x)
        ((in_carrier c.toBackground t).mp y)).mp h⟩
    · rintro ⟨x,y,h⟩
      exact ⟨⟨x,y⟩,(compare_iff c t ((in_carrier c.toBackground t).mp x)
        ((in_carrier c.toBackground t).mp y)).mpr h⟩
  · unfold relation filterPairs; exact sep_subset

end
end CanonicalContinuum.Flat.Block
