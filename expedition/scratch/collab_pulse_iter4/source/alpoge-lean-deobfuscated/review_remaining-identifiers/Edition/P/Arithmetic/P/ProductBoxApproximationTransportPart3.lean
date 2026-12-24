/- Reading edition
Shows that product box approximation passes to coordinate restrictions, individual
marginals, and renamings, with additive error when replacing a family by a nearby one.
-/

import P.Arithmetic.I.IntegerCoordinateApproximationLawsPart2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels ArithmeticCore.E

theorem is_probability_measure_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem is_probability_measure_joint_law {σ : Type} [Fintype σ] {Z : σ → IntegerObservable} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (extendedGroupLaw Z) :=
  is_probability_measure_map (measurable_local_family l)

theorem box_approx_restrict : profileRestriction := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := measurable_local_family h.1
  have h1 : extendedGroupLaw (Z ∘ e) = (extendedGroupLaw Z).map (fun x b => x (e b)) := by
    unfold extendedGroupLaw
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => uniformExpIntervalMeasure ((z ∘ e) b)) =
      (Measure.pi fun α => uniformExpIntervalMeasure (z α)).map (fun x b => x (e b)) :=
    (map_pi_comp_embedding (fun α => uniformExpIntervalMeasure (z α)) e).symm
  rw [h1, h2]
  have := is_probability_measure_joint_law h.1
  exact (total_variation_map_le _ _ _).trans h.2

theorem box_approx_marginal : profileMarginal := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := measurable_local_family h.1
  have h1 : pairConsistencyIndicator.map (Z α) = (extendedGroupLaw Z).map (fun x => x α) := by
    unfold extendedGroupLaw
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : uniformExpIntervalMeasure (z α) = (Measure.pi fun α => uniformExpIntervalMeasure (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => uniformExpIntervalMeasure (z α)) α).map_eq).symm
  rw [h1, h2]
  have := is_probability_measure_joint_law h.1
  exact (total_variation_map_le _ _ _).trans h.2

theorem box_approx_rename : profileRenaming := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).rename2 g, ?_⟩
  have e : extendedGroupLaw (renameFamily2 g Z) = extendedGroupLaw Z := by
    have h' := Measure.map_map (μ := pairConsistencyIndicator) (measurable_local_family h.1) (measurable_renaming g⁻¹)
    rw [map_renaming_eq_self] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem box_approx_of_disagreement : profileTransferByDisagreement := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := is_probability_measure_joint_law h.1
  have := is_probability_measure_joint_law l'
  have h1 : totalVariationDistance (extendedGroupLaw Z') (extendedGroupLaw Z) ≤ π' := by
    refine (total_variation_le_disagreement (PrimeCoordinates.Loc.stack l') (PrimeCoordinates.Loc.stack h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := total_variation_triangle (extendedGroupLaw Z') (extendedGroupLaw Z) (Measure.pi fun α => uniformExpIntervalMeasure (z α))
  linarith [h.2]

end ArithmeticCore.E.CoordIndex
