/- Reading edition
Shows t with D t = 1 is transcendental, expresses derivations through directional
derivatives, and that (1+x)⁻¹ is integral when x has positive valuation, then assembles a
derivation integrality result.
-/

module
public import P.Arithmetic.L.LocalDifferentialIntegralityCriteria
public import P.Arithmetic.U.UniformizerDerivativeAtPolynomialPrime
public import P.Arithmetic.R.RegularDifferentialViaUniformizer
public import P.Arithmetic.R.ResidueIndicatorsAndFiberBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
namespace DerivationIntegrality2

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem transcendental_of_derivation_eq_one (hK : ArithmeticResults.Curves2.IsCurveFunctionField k K) {D : Derivation k K K} {t : K}
    (ht : D t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hK.2 t halg
  rw [← hc, Derivation.map_algebraMap] at ht
  exact zero_ne_one ht

theorem derivation_eq_directional_mul2 [CharZero k] (hK : IsOneVarFunctionField k K) {w : K} (hw : Transcendental k w)
    (D : Derivation k K K) (u : K) : D u = differentialRatio k K w u * D w := by
  have := ValuationFiberBoundReduction.finite_dimensional_over_parameter3 hK w hw
  obtain ⟨hUniformizer, -⟩ := UniformizerDerivativeBound.parameter_differential_ne_zero_spans hw
  have h := congrArg D.liftKaehlerDifferential (UniformizerDerivativeBound.d_eq_directional_derivative_smul hw hUniformizer u)
  simpa [Derivation.liftKaehlerDifferential_comp_D] using h

theorem inv_one_add_mem {V : ValuationSubring K} {x : K} (hx : V.valuation x < 1) : (1 + x)⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, Valuation.map_one_add_of_lt _ hx, inv_one]

end DerivationIntegrality2

open DerivationIntegrality2 in
theorem derivation_integrality_assembly : DerivationIntegrality2 := by
  intro hU hDFamily hProdAux hCF k K _ _ _ _ hK D t hDNe A _ s hs V hV
  have hCK := hCF k K hK
  have ht : Transcendental k t := transcendental_of_derivation_eq_one hK hDNe
  have hfin := ValuationFiberBoundReduction.finite_dimensional_over_parameter3 hCK t ht
  by_cases hx : ∃ x : K, x ∉ V
  · obtain ⟨π, hπ⟩ := hU k K t ht hfin V hV hx
    have hValPi := RegularDifferentialCriterion.uniformizer_transcendental3 hV hπ
    have hDPiNe : D π ≠ 0 := by
      intro h0
      have h := derivation_eq_directional_mul2 hCK hValPi D t
      rw [h0, mul_zero, hDNe] at h
      exact one_ne_zero h
    have hu : D (1 + π) = D π := by simp
    have hlt : V.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, V.one_mem, (mul_one π).symm⟩
    have hMemV10 : ∀ a, s a / D π ∈ V := by
      intro a
      have hreg : IsIntegralDifferentialAt k K V (s a • KaehlerDifferential.D k K t) :=
        (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hs a) V) hV
      have h := (hProdAux hDFamily k K t ht hfin V π hV hπ (s a)).1 hreg
      rwa [derivation_eq_directional_mul2 hCK ht D π, hDNe, mul_one]
    obtain ⟨c, hMemV10, hSEq⟩ : ∃ c : A → K, (∀ a, c a ∈ V) ∧ ∀ a, s a = c a * D π :=
      ⟨fun a => s a / D π, hMemV10, fun a => (div_mul_cancel₀ _ hDPiNe).symm⟩
    refine ⟨1 + π, V.add_mem _ _ V.one_mem hπ.1, inv_one_add_mem hlt, hu ▸ hDPiNe, fun a => ?_, ?_⟩
    · rw [hu, hSEq a, mul_div_cancel_right₀ _ hDPiNe]
      exact hMemV10 a
    · intro a b
      have he : ∀ a, differentialRatio k K π (c a) ∈ V := fun a => hDFamily k K t ht hfin V π hV hπ (c a) (hMemV10 a)
      have hW : s a * D (s b) - s b * D (s a) =
          D π ^ 3 * (c a * differentialRatio k K π (c b) - c b * differentialRatio k K π (c a)) := by
        simp only [hSEq, Derivation.leibniz, smul_eq_mul, derivation_eq_directional_mul2 hCK hValPi D (c a),
          derivation_eq_directional_mul2 hCK hValPi D (c b)]
        ring
      rw [hu, hW, mul_div_cancel_left₀ _ (pow_ne_zero 3 hDPiNe)]
      exact V.sub_mem (V.mul_mem _ _ (hMemV10 a) (he b)) (V.mul_mem _ _ (hMemV10 b) (he a))
  · push Not at hx
    exact ⟨t, hx t, hx _, by rw [hDNe]; exact one_ne_zero, fun _ => hx _, fun _ _ => hx _⟩

end ArithmeticCore.HankelDeterminantsAndCurves
