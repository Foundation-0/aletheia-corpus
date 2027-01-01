import SieveInventory
import TransportOrdinary

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


theorem completeAt_iff :
    Sieve.completeAt (Sieve.inside W) I U X ↔ ClosedUnder W I U X := by
  have e {F : Z} (g : IsFunc X U F) :
      Sieve.large I U (fun i => ∀ j A, Sieve.atGraph F j A → i ∈ A) ↔
        I.sep (fun i => ∀ x ∈ X, i ∈ ev F x) ∈ U := by
    rw [large_iff]
    apply iff_of_eq
    congr 1
    ext i
    rw [mem_sep,mem_sep]
    apply and_congr_right
    intro _
    exact ⟨fun h x hx => h _ _ (at_iff.mpr (entry g hx)),fun h j A a =>
      (ev_eq (isFunc_iff.mp g).2.1 (at_iff.mp a)) ▸ h j (pair_mem_prod.mp (g.1 (at_iff.mp a))).1⟩
  exact ⟨fun h F a b => (e b).mp (h F (maps_iff.mpr ⟨a,b⟩)),fun h F f =>
    (e (maps_iff.mp f).2).mpr (h F (maps_iff.mp f).1 (maps_iff.mp f).2)⟩

theorem double_event (m : ModelsZF W) (u : IsMeasure W I U) (v : IsMeasure W J V)
    (E : Z → Z → Prop) (p : Pred₂ W E) :
    Sieve.large I U (fun i => ∃ w, w = V ∧ Sieve.large J w (E i)) ↔
      AE U (fun i => AE V (E i)) := by
  have hv := v.internal
  apply event m u (by unfold Pred; apply Rel.event m (Tm.const hv); exact p)
  intro i hi
  have l := m.trans _ (dom u) hi
  have h : Pred W (E i) :=
    p.fixed (P := fun z : Unit → Z => E (z ())) (w := fun _ => i) (fun _ => l)
  have b := event m v (p := E i) h (fun _ _ => Iff.rfl)
  exact ⟨fun ⟨_,rfl,r⟩ => b.mp r,fun g => ⟨_,rfl,b.mpr g⟩⟩

theorem commutes_iff (m : ModelsZF W) (u : IsMeasure W I U) (v : IsMeasure W J V) :
    Sieve.commutes (Sieve.inside W) I J U V ↔ Boundary.Commute W I J U V := by
  unfold Sieve.commutes Sieve.productRule Boundary.Commute
  simp only [tests_iff,at_iff]
  apply forall_congr'
  intro E
  apply forall_congr'
  intro h
  have hw := (mem_powers.mp h).1
  exact iff_congr (double_event m u v _ (by unfold Pred₂; model))
    (double_event m v u _ (by unfold Pred₂; model))

theorem wellorderable (m : ModelsZF W) (u : IsMeasure W I U)
    (o : ∃ a, Sieve.ordinal (Sieve.inside W) a ∧ Sieve.equalSize (Sieve.inside W) I a) :
    Wellorderable W I := by
  obtain ⟨a,t,h⟩ := o
  obtain ⟨ha,oa⟩ := ord_iff.mp t
  obtain ⟨f,g,_,l⟩ := reverse_bij m (dom u) ha (size_iff.mp h)
  exact ⟨a,ha,oa,image_iff.mp ⟨f,g,l⟩⟩

theorem equivalences (m : ModelsZF W) (u : IsMeasure W I U) (v : IsMeasure W J V)
    (h : Criterion W I U X J V) : Sieve.equivalences (Sieve.inside W) I U X J V := by
  have a : (∀ Y V, Sieve.surjects (Sieve.inside W) X Y → Sieve.measure (Sieve.inside W) Y V →
      Sieve.commutes (Sieve.inside W) I Y U V) ↔ AllCommute W I U X :=
    ⟨fun k Y _ s V v => (commutes_iff m u v).mp (k Y V (image_iff.mpr s) ((measure_iff m).mpr v)),
     fun k Y V s v => (commutes_iff m u ((measure_iff m).mp v)).mpr
       (k Y v.1.1 (image_iff.mp s) V ((measure_iff m).mp v))⟩
  have b : (∀ Y V, Sieve.surjects (Sieve.inside W) X Y → Sieve.measure (Sieve.inside W) Y V →
      Sieve.compare (Sieve.inside W) I Y U V) ↔ AllCompare W I U X :=
    ⟨fun k Y _ s V v => (compare_iff m u v).mp (k Y V (image_iff.mpr s) ((measure_iff m).mpr v)),
     fun k Y V s v => (compare_iff m u ((measure_iff m).mp v)).mpr
       (k Y v.1.1 (image_iff.mp s) V ((measure_iff m).mp v))⟩
  unfold Sieve.equivalences
  rw [a,b,completeAt_iff,compare_iff m u v,product_iff m u v]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.1.trans h.2.2.2.1⟩


end
end SieveTransport
