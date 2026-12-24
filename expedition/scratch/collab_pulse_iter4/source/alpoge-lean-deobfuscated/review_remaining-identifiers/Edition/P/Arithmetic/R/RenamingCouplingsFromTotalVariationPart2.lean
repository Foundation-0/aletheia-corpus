/- Reading edition
Constructs finite renamings that realize disagreement bounds from total variation
estimates, including families near a common product law and individual box samples.
-/

import P.Arithmetic.I.IntegerCoordinateApproximationLawsPart2
import P.Arithmetic.P.ProductBoxApproximationTransportPart3
import P.Auxiliary.S.ScaleAssemblyHypothesesAndCertificates

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels ArithmeticCore.E

private theorem rename_ne_iff_exists_coord_ne {σ : Type} (g : finiteRenamingGroup) (Z Z' : σ → IntegerObservable) (ω : SampleDomain) :
    (rename2 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, renameFamily2 g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem isAdapted_of_rename_mismatch_le {σ : Type} [Fintype σ] (g : finiteRenamingGroup) (Z Z' : σ → IntegerObservable) (π : ℝ)
    (h : pairConsistencyIndicator.real {ω | rename2 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : IsAdapted (renameFamily2 g Z) Z' π := by
  unfold IsAdapted prob
  have e : {ω | ∃ α, renameFamily2 g Z α ω ≠ Z' α ω} = {ω | rename2 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (rename_ne_iff_exists_coord_ne g Z Z' ω).symm
  rw [e]
  exact h

theorem exists_adapted_renaming_on : finiteSupportRenamingCoupling := by
  intro σ _ Z Z' I π hDataZ hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set CoordSlot) := fun ω ω' e => funext fun α => hDataZ α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set CoordSlot) := fun ω ω' e => funext fun α => hZ' α e
  have m := measurable_of_local (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := measurable_of_local (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (extendedGroupLaw Z) := is_probability_measure_map m
  haveI : IsProbabilityMeasure (extendedGroupLaw Z') := is_probability_measure_map m'
  obtain ⟨g, hg, hoff⟩ := PrimeCoordinates.exists_renaming_mismatch_le d d' (ε := π) fun A => by
    have := abs_sub_le_total_variation (extendedGroupLaw Z) (extendedGroupLaw Z') A
    unfold extendedGroupLaw at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, isAdapted_of_rename_mismatch_le g Z Z' π hoff⟩

theorem exists_adapted_renaming : localRenamingCoupling := by
  intro σ _ Z Z' π hDataZ hZ' hπ
  obtain ⟨g, hg⟩ := exists_renaming_coupling (PrimeCoordinates.Loc.stack hDataZ) (PrimeCoordinates.Loc.stack hZ')
  exact ⟨g, isAdapted_of_rename_mismatch_le g Z Z' π (hg.trans hπ)⟩

theorem exists_renaming_of_common_target : commonProfileRenamingCoupling := by
  intro σ _ Z Z' z π π' hDataZ hZ'
  have m := measurable_of_local (PrimeCoordinates.Loc.stack hDataZ.1)
  have m' := measurable_of_local (PrimeCoordinates.Loc.stack hZ'.1)
  haveI : IsProbabilityMeasure (extendedGroupLaw Z) := is_probability_measure_map m
  haveI : IsProbabilityMeasure (extendedGroupLaw Z') := is_probability_measure_map m'
  have ht : totalVariationDistance (extendedGroupLaw Z) (extendedGroupLaw Z') ≤ π + π' := by
    refine (total_variation_triangle (extendedGroupLaw Z) (Measure.pi fun α => uniformExpIntervalMeasure (z α)) (extendedGroupLaw Z')).trans ?_
    rw [total_variation_symm (Measure.pi fun α => uniformExpIntervalMeasure (z α)) (extendedGroupLaw Z')]
    exact add_le_add hDataZ.2 hZ'.2
  exact exists_adapted_renaming Z Z' (π + π') hDataZ.1 hZ'.1 ht

theorem exists_sample_renaming : centeredCoordinateCoupling := by
  intro X x π hX hx
  have hXProp := ScaleAssembly.loc_sample x
  have m0 := measurable_of_local hXProp
  have hMeasProp := measurable_of_local hX.1
  haveI : IsProbabilityMeasure (pairConsistencyIndicator.map (PrimeCoordinates.centeredCoord x 0)) := is_probability_measure_map m0
  haveI : IsProbabilityMeasure (pairConsistencyIndicator.map X) := is_probability_measure_map hMeasProp
  obtain ⟨g, hg⟩ := exists_renaming_coupling hXProp hX.1
  refine ⟨g, ?_⟩
  have ht : totalVariationDistance (pairConsistencyIndicator.map (PrimeCoordinates.centeredCoord x 0)) (pairConsistencyIndicator.map X) ≤ π := by
    refine (total_variation_triangle _ (uniformExpIntervalMeasure x) _).trans ?_
    rw [total_variation_symm (uniformExpIntervalMeasure x) (pairConsistencyIndicator.map X)]
    linarith [ScaleAssembly.dependence_sample_nonpos hx, hX.2]
  exact hg.trans ht

end ArithmeticCore.E.CoordIndex
