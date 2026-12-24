/- Reading edition
Combines flat multiplier existence with two auxiliary hypotheses to construct the required
auxiliary data for period representations.
-/

import P.Arithmetic.F.FlatnessAuxiliaryStatements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

theorem auxiliary_reduction : AuxiliaryReduction := by
  intro hFE hAEstimate hSystemInput F _ _ ι κ Φ Ψ _ n k c hn hΦ
  obtain ⟨Δ, hDeltaNeZero, hDeltaMul, hDeltaSize, hFortyLeSize⟩ := hFE F n hn
  have hFortyLeTheta : 40 ≤ c.θ := hFortyLeSize.trans c.size.1
  have hDeltaBoundLeTheta : 4 * (logHouse Δ + Real.log (3 * idealApproximationConstant F)) ≤ c.θ := hDeltaSize.trans c.size.1
  obtain ⟨y, hy, hPointwise, hIntegralZero, hThetaPos, hThetaLe2, hInfThetaLower⟩ := hAEstimate F ι κ Φ Ψ n k c Δ hΦ hDeltaNeZero hDeltaBoundLeTheta hFortyLeTheta
  have hProdDvdSum : ∏ g, aeval c.z (c.Λ g) ∣ ∑ f, y f * aeval c.z (c.Λ f) :=
    Finset.dvd_sum fun f _ => dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (hy f)) _
  obtain ⟨U, M, hU, hMBound, hDeltaDvdU, hDeltaM, hM, hUProperty, hUSub, hLogNormLower, hSystem⟩ :=
    hSystemInput F ι κ Φ Ψ n k c Δ _ hDeltaNeZero hThetaPos hDeltaBoundLeTheta hProdDvdSum
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hcard : Fintype.card Φ = 0 := Nat.le_zero.mp (h0 ▸ hΦ)
      haveI : IsEmpty Φ := Fintype.card_eq_zero_iff.mp hcard
      exact hThetaPos (by simp)
    · exact h0
  have hOneLeKCube : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hCProperty := c.weightedDifferenceLowerBound
  refine ⟨⟨Δ, y, U, M, ⟨hDeltaNeZero, hU, hMBound, hThetaPos⟩, ⟨hDeltaMul, hDeltaDvdU, hDeltaM, fun f => (dvd_mul_right _ _).trans (hy f)⟩,
    ⟨hDeltaSize, hFortyLeTheta, hM, ?_, hThetaLe2⟩, hPointwise, hIntegralZero, ⟨hUProperty, ?_⟩, hSystem⟩⟩
  · have h1 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left (by linarith) hOneLeKCube
    nlinarith
  · have h2 : finrank ℚ F * ((10 * (k : ℝ) ^ 3 + 3) * c.θ) ≤ finrank ℚ F * logNorm2 U := by
      have h3 : 0 ≤ (finrank ℚ F : ℝ) * (c.θ - 2) := mul_nonneg hd.le (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h2 hd

end ArithmeticCore.Flat
