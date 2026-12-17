/- Reading edition
Splits off one coordinate of a product measure to bound the profile error caused by a
shift depending only on the remaining coordinates.
-/

import P.Arithmetic.I.IntegerCoordinateApproximationLawsPart2
import P.Arithmetic.P.ProductBoxApproximationTransportPart3
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels ArithmeticCore.E

namespace PowerSeriesLemmas
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def shiftCoordinate (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def splitCoordinate (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def joinedThresholdExpr (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ := fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def shiftSplitCoordinate (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (joinedThresholdExpr α (0, c.2)), c.2)

theorem join_split_coordinate (α : σ) (x : σ → ℤ) : joinedThresholdExpr α (splitCoordinate α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [joinedThresholdExpr, splitCoordinate]
  · simp [joinedThresholdExpr, splitCoordinate, hβ]

theorem split_coordinate_shift (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    splitCoordinate α (shiftCoordinate α f x) = shiftSplitCoordinate α f (splitCoordinate α x) := by
  refine Prod.ext ?_ ?_
  · show shiftCoordinate α f x α = x α + f (joinedThresholdExpr α (0, fun b => x b))
    rw [shiftCoordinate, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [joinedThresholdExpr, hi']
  · funext b
    show shiftCoordinate α f x b = x b
    rw [shiftCoordinate, Function.update_of_ne b.2]

theorem tv_le_tv_map_split_coordinate (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalVariationDistance μ ν ≤ totalVariationDistance (μ.map (splitCoordinate α)) (ν.map (splitCoordinate α)) := by
  haveI : IsProbabilityMeasure (μ.map (splitCoordinate α)) := is_probability_measure_map Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (splitCoordinate α)) := is_probability_measure_map Measurable.of_discrete
  have h := total_variation_map_le (μ.map (splitCoordinate α)) (ν.map (splitCoordinate α)) (joinedThresholdExpr α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : joinedThresholdExpr α ∘ splitCoordinate α = id := funext fun x => join_split_coordinate α x
  rwa [e, Measure.map_id, Measure.map_id] at h

theorem map_split_coordinate_pi_box (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => uniformExpIntervalMeasure (z β)).map (splitCoordinate α) =
      (uniformExpIntervalMeasure (z α)).prod (Measure.pi fun b : {b // b ≠ α} => uniformExpIntervalMeasure (z b)) := by
  have h := PiMeasureBox.map_pi_eval_prod_eq (fun β => uniformExpIntervalMeasure (z β)) α (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => uniformExpIntervalMeasure (z β)).map (fun x => x α) = uniformExpIntervalMeasure (z α) :=
    (measurePreserving_eval (fun β => uniformExpIntervalMeasure (z β)) α).map_eq
  have h2 : (Measure.pi fun β => uniformExpIntervalMeasure (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => uniformExpIntervalMeasure (z b) :=
    PiMeasureBox.map_pi_comp_embedding (fun β => uniformExpIntervalMeasure (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h

theorem pi_box_outside_measure_zero {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => uniformExpIntervalMeasure (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => uniformExpIntervalMeasure (w b)) (PiMeasureBox.box_measure_outside_zero (w b))]
  simp

end PowerSeriesLemmas
open PowerSeriesLemmas

theorem box_approx_coordinate_shift : profileBoundedCoordinateShift := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := measurable_local_family h.1
  have hNNonneg : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (PrimeCoordinates.Loc.stack h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hUpdateMap : extendedGroupLaw (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) = (extendedGroupLaw Z).map (shiftCoordinate α f) := by
    unfold extendedGroupLaw
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [shiftCoordinate]
    · simp [shiftCoordinate, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (extendedGroupLaw Z) := is_probability_measure_map hl
  haveI : IsProbabilityMeasure ((extendedGroupLaw Z).map (shiftCoordinate α f)) :=
    is_probability_measure_map Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => uniformExpIntervalMeasure (z β)).map (shiftCoordinate α f)) :=
    is_probability_measure_map Measurable.of_discrete
  rw [hUpdateMap]
  have h1 : totalVariationDistance ((extendedGroupLaw Z).map (shiftCoordinate α f)) ((Measure.pi fun β => uniformExpIntervalMeasure (z β)).map (shiftCoordinate α f)) ≤ π :=
    (total_variation_map_le _ _ _).trans h.2
  have h2 : totalVariationDistance ((Measure.pi fun β => uniformExpIntervalMeasure (z β)).map (shiftCoordinate α f)) (Measure.pi fun β => uniformExpIntervalMeasure (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (tv_le_tv_map_split_coordinate α _ _).trans ?_
    have e : ((Measure.pi fun β => uniformExpIntervalMeasure (z β)).map (shiftCoordinate α f)).map (splitCoordinate α) =
        ((Measure.pi fun β => uniformExpIntervalMeasure (z β)).map (splitCoordinate α)).map (shiftSplitCoordinate α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (split_coordinate_shift α f hf)
    rw [e, map_split_coordinate_pi_box]
    have hb : (Measure.pi fun b : {b // b ≠ α} => uniformExpIntervalMeasure (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 := pi_box_outside_measure_zero _
    have hs := tvDist_skew_prod_le (uniformExpIntervalMeasure (z α)) (uniformExpIntervalMeasure (z α)) (Measure.pi fun b : {b // b ≠ α} => uniformExpIntervalMeasure (z b))
      (fun w x => x + f (joinedThresholdExpr α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) := fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (joinedThresholdExpr α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [joinedThresholdExpr, (Real.exp_pos _).le]
          · simpa [joinedThresholdExpr, hβ] using hw' ⟨β, hβ⟩
        refine (tvDist_box_translate_le (z α) (f (joinedThresholdExpr α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (total_variation_triangle _ _ _).trans (add_le_add h1 h2)

end ArithmeticCore.E.CoordIndex
