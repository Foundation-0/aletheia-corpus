import Continuum.BlockOrder
import UniversalDet.StageSupport
import UniversalDet.IterationProjection

/- Adapted from UniversalDet.StageProjection for mixed row types. -/
namespace CanonicalContinuum.Flat.Block
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
variable {M H I p q r P R : Z} {S : Series} {i b j : Ord}

theorem prior_take (h : Strong M S i p q) (le : b ≤ i) :
    Strong M S b (takeBelow b.toZFSet p) (takeBelow b.toZFSet q) := by
  intro j hj
  rw [twice hj.le,line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj),
    line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)]
  exact h _ (hj.trans_le le)

theorem Strong.mono (h : Strong M S i p q) (le : b ≤ i) : Strong M S b p q :=
  fun _ hj => h _ (hj.trans_le le)

theorem active_empty (g : Z) : Row.active ∅ g = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨_,_,_,h,_⟩
  exact notMem_empty _ h

theorem through_cut (le : b ≤ i) :
    Strong M S i p (takeBelow b.toZFSet q) ↔ Strong M S b p q := by
  constructor
  · intro h j hj
    have k := h j (hj.trans_le le)
    rwa [line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)] at k
  · intro h j _ g gen a
    rcases lt_or_ge j b with lt|ge
    · rw [line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)]
      exact h _ lt g gen a
    · rw [tidy_take.missing ge,active_empty]
      exact Set.empty_subset _

theorem Strong.extend (h : Strong M S b p q) (t : Tidy b.toZFSet q) (le : b ≤ i) :
    Strong M S i p q := by
  have a := (through_cut le).mpr h
  rwa [t.fixed] at a

theorem reflexive : Strong M S i p p := fun _ _ _ _ _ => Set.Subset.rfl

theorem Strong.trans (k : Strong M S i p q) (h : Strong M S i q r)
    (c : Prior M S i) (a : Condition M S i p) (d : Condition M S i q) :
    Strong M S i p r := by
  intro j hj g gen hp
  have rel := ((c.prev _ hj).rel _ _).mpr ⟨c.projects a hj,c.projects d hj,prior_take k hj.le⟩
  have hq := gen.upward _ hp _ (c.projects d hj) rel
  exact (h j hj g gen hq).trans (k j hj g gen hp)

theorem Identifies.base (d : Identifies M S i P R) (c : Prior M S i)
    (hp : P ∈ M) (hr : R ∈ M) : Base M P R := by
  refine ⟨c.model,hp,hr,d.typed,fun p a => (d.rel _ _).mpr ⟨a,a,reflexive⟩,?_⟩
  intro p q r x y
  obtain ⟨u,v,k⟩ := (d.rel _ _).mp x
  obtain ⟨_,w,h⟩ := (d.rel _ _).mp y
  exact (d.rel _ _).mpr ⟨u,w,k.trans h c ((d.carrier _).mp u) ((d.carrier _).mp v)⟩

theorem Identifies.top (d : Identifies M S i P R) (c : Background M S i) :
    IsTop P R ∅ := by
  have k := (d.carrier _).mpr (empty c)
  refine ⟨k,fun p hp => (d.rel _ _).mpr ⟨hp,k,?_⟩⟩
  intro j _ g _ _
  have z : Tidy (0 : Ord).toZFSet ∅ := fun _ h => (notMem_empty _ h).elim
  rw [z.missing zero_le,active_empty]
  exact Set.empty_subset _

theorem strong_join (a : Tidy b.toZFSet q) (h : Strong M S b q (takeBelow b.toZFSet p)) :
    Strong M S i (joinAt b q p) p := by
  intro j hj
  rcases lt_or_ge j b with lt|ge
  · have e : takeBelow j.toZFSet (joinAt b q p) = takeBelow j.toZFSet q := by
      rw [← twice (i := b) lt.le,join_take a]
    rw [e,join_low lt]
    have k := h j lt
    rwa [line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)] at k
  · rw [join_high a ge]
    exact fun _ _ _ => Set.Subset.rfl

theorem Identifies.sub (d : Identifies M S i P R) (c : Prior M S i) (hb : b < i) :
    (S b).P ⊆ P := by
  intro p hp
  exact (d.carrier _).mpr ((((c.prev _ hb).carrier _).mp hp).extend c.toBackground hb.le)

theorem Identifies.restrict (d : Identifies M S i P R) (c : Prior M S i) (hb : b < i)
    (hp : p ∈ (S b).P) (hq : q ∈ (S b).P) :
    relates (S b).R p q ↔ relates R p q := by
  have a := c.prev _ hb
  rw [a.rel,d.rel]
  exact ⟨fun k => ⟨d.sub c hb hp,d.sub c hb hq,
    k.2.2.extend ((a.carrier _).mp hq).tidy hb.le⟩,fun k => ⟨hp,hq,k.2.2.mono hb.le⟩⟩

theorem Identifies.projection (d : Identifies M S i P R) (c : Prior M S i) (hb : b < i) :
    Projection P R (S b).P (S b).R := by
  have a := c.prev _ hb
  refine ⟨d.sub c hb,fun _ hp _ hq => (d.restrict c hb hp hq).mp,?_⟩
  intro p hp
  have r := (d.carrier _).mp hp
  have x := c.projects r hb
  refine ⟨_,x,(d.rel _ _).mpr ⟨hp,d.sub c hb x,(through_cut hb.le).mpr reflexive⟩,?_,?_⟩
  · intro q hq k
    have z := prior_take ((d.rel _ _).mp k).2.2 hb.le
    rw [((a.carrier _).mp hq).tidy.fixed] at z
    exact (a.rel _ _).mpr ⟨x,hq,z⟩
  · intro q hq k
    have y := (a.carrier _).mp hq
    have z := (d.carrier _).mpr (r.join c.toBackground hb.le y)
    refine ⟨_,z,(d.rel _ _).mpr ⟨z,hp,strong_join y.tidy ((a.rel _ _).mp k).2.2⟩,
      (d.rel _ _).mpr ⟨z,d.sub c hb hq,?_⟩⟩
    have l : Strong M S i (joinAt b q p) (takeBelow b.toZFSet (joinAt b q p)) :=
      (through_cut hb.le).mpr reflexive
    rwa [join_take y.tidy] at l

end
end CanonicalContinuum.Flat.Block
