/- Reading edition
Re-exports the iterate facts, namely nonnegativity, antitonicity, bounded increments,
vanishing for nonpositive gain, measurability, scaling bounds and Lipschitz dependence on
the gain.
-/

module
public import P.ZeroEstimates.T.ThresholdIterationDefinitions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import P.ZeroEstimates.I.IterateGapLowerBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.ThresholdIteration

theorem iterate_nonneg (γ e : ℝ) (N i : ℕ) : 0 ≤ thresholdIterate γ e N i :=
  Preliminaries.iterate_nonneg γ e N i

theorem iterate_antitone {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (thresholdIterate γ e N) :=
  Preliminaries.iterate_antitone he N

theorem iterate_le_succ_add_gain {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : thresholdIterate γ e N i ≤ thresholdIterate γ e N (i + 1) + max γ 0 :=
  Preliminaries.iterate_le_succ_add_gain he N i

theorem iterateBound_le_quarter {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : thresholdIterate γ e N i ≤ N / 4 :=
  Preliminaries.iterateBound_le_quarter hγ he N i

theorem iterate_eq_zero_of_gain_nonpos {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : thresholdIterate γ e N = 0 :=
  Preliminaries.iterate_eq_zero_of_gain_nonpos hγ he N

theorem measurable_iterate {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => thresholdIterate (γ μ) e N i :=
  Preliminaries.measurable_iterate hγ e N i

theorem iterate_between_scaled_bounds {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * thresholdIterate 1 0 N i - e * N ≤ thresholdIterate γ e N i ∧ thresholdIterate γ e N i ≤ γ * thresholdIterate 1 0 N i :=
  Preliminaries.iterate_between_scaled_bounds hγ he N i

theorem half_le_gap_of_lt (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ thresholdIterate 1 0 ((4 * j + 2) ^ 3) i - thresholdIterate 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
  Preliminaries.half_le_gap_of_lt j hi

theorem iterate_abs_diff_le_gain_diff {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |thresholdIterate γ e N i - thresholdIterate γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| :=
  Preliminaries.iterate_abs_diff_le_gain_diff he N i

end ZeroEstimates.ThresholdIteration
