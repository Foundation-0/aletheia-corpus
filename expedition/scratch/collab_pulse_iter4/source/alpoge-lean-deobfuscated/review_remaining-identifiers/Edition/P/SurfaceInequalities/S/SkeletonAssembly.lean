/- Reading edition
Combines a skeleton construction with three auxiliary hypotheses and the saturation fact
to establish a conditional local property for every natural parameter.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem skeleton_assembly : SectionExistenceStep := by
  intro T h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS n
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have sk := T.loc.skel L S
  have key : 2 ≤ n → ∀ y ∈ S.gluedDifferentials n 0, ∃ s ∈ gaussSupNormUnitBall X b.1 n, ∀ β : S.ComponentPlace, β.2.OrderAtLeast3 0 (y β.1 * S.gen β ^ (n : ℤ)) ∧
      ∃ u, u ≠ 0 ∧ β.2.order3 u = 0 ∧ (β ∈ S.nodeSupport2 → β.2.val u = 1) ∧ sectionReduction X M n β s = y β.1 * S.gen β ^ (n : ℤ) * u :=
    fun hn y hy => by
    obtain ⟨q, hJetPreds, hScalarsForm, rfl⟩ := T.point_bound_inputs.form.map_inl3 L Ω F t₀ hB hg X b S M hM hS n (by omega) y hy
    refine ⟨q, ⟨hJetPreds, hScalarsForm⟩, fun β => ⟨?_, ?_⟩⟩
    · have := β.2.bounded_mul67 hC.existence3 ((hC.spaceMono _ _ _ _).mp (((sk.2.2.2.2.2.1 n 0 _ fun _ _ => rfl).mp hy).1 β.1) β.2)
        (.inr (β.2.order_zpow2 hC.existence3 (sk.2.2.1 β).1 n).ge)
      refine β.2.bounded_mono232 (le_of_eq ?_) this
      simp [(sk.2.2.1 β).2, mul_add]
    · obtain ⟨u, u0, u1, hValEq53, hUnitBound⟩ := (T.point_bound_inputs.form.realize L Ω F t₀ hB X b S M hM.pre β n q).2.2.2
      rw [(T.point_bound_inputs.form.gaussSupNorm L Ω F t₀ hB X b S M hM.pre n (by omega) q hJetPreds).2, Finset.sup_le_iff] at hScalarsForm
      exact ⟨u, u0, u1, hValEq53, by rw [sectionReduction, ← zpow_natCast, hUnitBound (hScalarsForm _ (Finset.mem_univ _))]⟩
  have hUniqueLift := fun (β : S.ComponentPlace) {a a'} => β.2.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (a := a) (b := a')
  refine ⟨fun hn γ => ?_, fun hn E e1 e2 l => ?_, fun hn γ hγ => ?_⟩
  · obtain ⟨y, hYMem36, y2⟩ := h3 L S γ n hS (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y hYMem36
    obtain ⟨g, u, u0, u1, -, e⟩ := s2 γ
    refine ⟨s, s1, ?_⟩
    rw [e, hUniqueLift γ g (.inr u1.ge)]
    exact mul_ne_zero y2 ((γ.2.val_ne_zero_iff2 hC u0 (.inr u1.ge)).mpr u1)
  · obtain ⟨y, hYMem36, y2⟩ := h1 L S E n l hS e1 e2 (by omega)
    obtain ⟨s, s1, s2⟩ := key hn y hYMem36
    refine ⟨s, s1, fun β h => ?_⟩
    obtain ⟨g, u, -, u1, hValEq53, e⟩ := s2 β
    rw [e, hUniqueLift β g (.inr u1.ge), hValEq53 (Finset.mem_filter.mp (e1 h)).1, mul_one, y2 β h]
  · obtain ⟨y, hYMem36, y2, hLastComp⟩ := (h2 L S γ n hγ).2 (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y hYMem36
    refine ⟨s, s1, ?_, fun β h h' => ?_⟩
    · obtain ⟨-, u, u0, u1, -, e⟩ := s2 γ
      rw [e, hC.existence3 _ _ _ _ _ (fun h => by simp only [h, Place5.valuation_order_zero, zero_ne_one] at y2) u0, y2, u1, add_zero]
    · obtain ⟨-, u, -, u1, -, e⟩ := s2 β
      rw [e]
      exact β.2.bounded_mono232 (by omega) (β.2.bounded_mul67 hC.existence3 (hLastComp β h h') (.inr u1.ge))

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
