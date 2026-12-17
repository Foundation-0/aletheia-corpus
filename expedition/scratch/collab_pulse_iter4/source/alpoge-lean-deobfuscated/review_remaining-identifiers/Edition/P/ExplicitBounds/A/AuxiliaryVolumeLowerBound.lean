/- Reading edition
Combines the volume inequality and two lower bounds to obtain an explicit lower bound for
x and the required initial ratio estimates.
-/

import P.ExplicitBounds.A.ArithmeticAuxiliaryDataRequirements

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2

theorem lower_bound_of_volume_and_lift_estimates {N q d t : ℕ} {S E psiCoeff radius6 x J : ℝ} (hN : 2 ≤ N) (hd : 1 ≤ d) (hIndexJ : 0 < J)
    (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hψ : ((d : ℝ) * (2 * importedKappa11 N q d t * weightDenominator N q d t + importedKappa11 N q d t) - importedKappa9 N q t *
        S - d * N * importedKappa8 N
        q - d) * J ≤ psiCoeff)
    (hu : importedKappa9 N q t * E - importedKappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * importedKappa8 N q * J ≤ radius6)
    (hx : psiCoeff + radius6 ≤ x) :
    ((d : ℝ) * (2 * importedKappa11 N q d t * weightDenominator N q d t + importedKappa11 N q d t + 1) + 1) * J ≤ x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (importedKappa9 N q t : ℝ) = 16 * N * importedKappa8 N q * ((t : ℝ) + 1) := by
    simp only [importedKappa9]; push_cast; ring
  have hOneLeKappa : (1 : ℝ) ≤ importedKappa8 N q := by
    have : 0 < importedKappa8 N q := by unfold importedKappa8; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (importedKappa9 N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ importedKappa9 N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (importedKappa9 N q t : ℝ) * (d * J / ((t : ℝ) + 1)) = 16 * N * importedKappa8 N q * d * J := by
    rw [hl]; field_simp
  have h3 : (importedKappa9 N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) = 4 * N * importedKappa8 N q * d * J := by
    rw [hl]; field_simp; ring
  have hTwoLeNKappa : (2 : ℝ) ≤ N * importedKappa8 N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * importedKappa8 N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right hTwoLeNKappa (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]

theorem initial_stage_estimate_bounds : InitialExponentInequality := by
  intro N q d t u S E psiCoeff radius6 x J hN hd hIndexJ hvol hψ hu hx
  have hAuxBound := lower_bound_of_volume_and_lift_estimates hN hd hIndexJ hvol hψ hu hx
  have hT : (1 : ℝ) ≤ initialExponent N q d t := by
    have : 0 < initialExponent N q d t := by unfold initialExponent; positivity
    exact_mod_cast this
  have hK : (1 : ℝ) ≤ complexityBound N q d t u := by
    have : 0 < complexityBound N q d t u := by unfold complexityBound; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * importedKappa11 N q d t * weightDenominator N q d t + importedKappa11 N q d t + 1) + 1 ≤ x / J := by
    rw [le_div_iff₀ hIndexJ]; exact hAuxBound
  have hReciprocalLeOne : 1 / (complexityBound N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ initialExponent N q d t)
  refine ⟨by simp only [nullWeightThreshold]; positivity, ?_⟩
  simp only [nullWeightThreshold, nullExponent]
  nlinarith [hm, hReciprocalLeOne, hT]

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
