/- Reading edition
Combines band approximants, independent sites and a Chebotarev-type estimate for the
Frobenius share to derive a weighted explicit-formula style bound for the field.
-/

module

public import P.Zeta.U.UniformParameterSelection
public import P.Zeta.P.PrimeCorrelationSumBound

@[expose] public section

noncomputable section

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem weightedExplicitBound_of_inputs (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) (hR : ExistsIndependentSites L) (hC : ChebotarevEquidistributed (frobeniusShare L)) : primeCorrelationStatement L := by
  intro w₀ β₀ hBeta hBetaLe
  obtain ⟨K₀, Q, cH, hApplication⟩ := exists_uniform_constants_nonempty hH hR hC
  refine ⟨K₀, Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q, 12, fun a => ?_⟩
  by_cases ha : 0 ≤ a
  · obtain ⟨c₀, hC0Spec⟩ := RefinedSetup.quantitative_approximation_bound hH hR hC β₀ 12 a K₀ Q cH
    obtain ⟨constK, upperExponent, c₁, hApproxSpec3⟩ := hApplication β₀ 12 a hBeta hBetaLe le_rfl ha c₀
    refine ⟨c₁, fun B => ?_⟩
    obtain ⟨x₁, hx₁⟩ := hApproxSpec3 c₁ le_rfl B
    obtain ⟨x₂, hx₂⟩ := hC0Spec c₀ le_rfl constK upperExponent c₁ B
    refine ⟨max x₁ x₂, ?_⟩
    intro x hx η hEtaLe hEtaSmall2 K hK w _ sc h hS q _ hqLower hTwoLe N I matrixBlock hN hI hEval start num ψ hψ hnum hPsiNonneg hst hap D J
      hFamilyEstimate
    let setup : ZeroDensityData L β₀ 12 a c₁ B :=
      { x := x, η := η, K := K, w := w, sc := sc, h := h, q := q, qNeZero := inferInstance, N := N, I := I,
        matrixBlock := matrixBlock, start := start, num := num, ψ := ψ, D := D, J := J, hEtaLower4 := hEtaLe, etaLe := hEtaSmall2, primeField := hK,
        hSieve2 := hS, xsq_le_log := hqLower, log_two_mul_cube_le := hTwoLe, hNLeTwoTheta := hN, index_le_pow := hI, card_fiber_le := hEval, psi_le_num := hψ,
        num_le := hnum, ψ_zero := hPsiNonneg, hStartLe := hst, pairwise_first_rows_independent := hap, hChoice4 := hFamilyEstimate }
    by_cases hI0 : I = 0
    · exact ZeroDensityData.correlation_bound_of_I_eq_zero setup hI0 K₀ _
    · obtain ⟨R⟩ := hx₁ setup (le_of_max_le_left hx) (Nat.one_le_iff_ne_zero.mpr hI0)
      exact hx₂ setup R (le_of_max_le_right hx)
  · refine ⟨0, fun B => ⟨1, ?_⟩⟩
    intro x hx η hEtaLe hEtaSmall2
    have h1 : (1 : ℝ) ≤ x ^ (-a) := Real.one_le_rpow hx (by linarith)
    linarith

end ZetaTheory
