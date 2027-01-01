import Intrinsic.ColumnTests

/-! The column family obtained on the ordinal is pushed down by
one internal graph. A preimage test handles each relation. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

namespace Reverse
variable {L Z₀ p d M W K T f a r : Z}


theorem event_iff (m : ModelsZF D) (hl : L ∈ D) (hp : p ∈ D)
    (v : IsMeasure D J V) (q : Family D J L F) (he : E ∈ D) :
    event J L p F E ∈ V ↔ AE V fun t => AE (ev F t) fun i => pair (ev p i) t ∈ E := by
  have hj := dom v
  have hf := q.1
  have act : Pred D (fun t => sectionAt L p E t ∈ ev F t) := by
    unfold sectionAt
    model
  refine Iff.trans ⟨AE.of_sep,fun a => a.closed m v act⟩ (AE.congr v ?_)
  intro t ht
  have a := m.trans _ hj ht
  exact ⟨AE.of_sep,fun b => b.closed m (q.atIndex ht) (by model)⟩

theorem reindex (m : ModelsZF D) (hi : I ∈ D) (hl : L ∈ D) (hp : p ∈ D)
    (proj : IsFunc L I p) (v : IsMeasure D J V) (q : Family D J L F)
    (all : ∀ E ∈ powers D (prod I J), E ∈ H ↔ event J L p F E ∈ V) :
    ∃ P, Columns D I J V H P := by
  let c t := push D I (ev F t) (ev p)
  have box : powers D I ∈ D := m.power _ hi
  have hf := q.1
  have f : Fn D (ev p) := by model
  have g : Fn D c := by unfold c push; model
  have ok (t) (h : t ∈ J) : AE (ev F t) fun i => ev p i ∈ I :=
    AE.of_all (q.atIndex h) fun _ k => value proj k
  refine ⟨_,family_graph m (dom v) g (fun _ h => push_measure m (q.atIndex h) hi f (ok _ h)),?_⟩
  intro E e
  have k := (mem_powers.mp e).1
  refine (all E e).trans ((event_iff m hl hp v q k).trans (AE.congr v ?_))
  intro t ht
  have tD := m.trans _ (dom v) ht
  rw [ev_graph ht]
  exact (push_event m (q.atIndex ht) hi f (ok _ ht)
    (p := fun i => pair i t ∈ E) (by model)).symm

end Reverse

end
end UniversalDet.Intrinsic
