/- Reading edition
Proves the birational tensor extension statement by contradiction, assuming a nonvanishing
power and deducing finite dimensionality of a subspace from a positive rank bound.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics
import P.Arithmetic.D.DescentDivisorDimensionBound

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module IntermediateField

theorem birational_of_tensor_extension : RatiosGenerateFieldOfCurveFacts := by
  intro hL k F _ _ _ _ E U hU hUNeBot h2
  by_contra hNonzero
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u₀, hUZeroMem, hU0Ne⟩ : ∃ u ∈ U, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun h => by
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨u₁, hUOneMem, hu₁⟩ : ∃ u₁ ∈ U, u₁ ∉ Submodule.span k {u₀} := by
    by_contra h
    push Not at h
    have hle := Submodule.finrank_mono (show U ≤ Submodule.span k {u₀} from h)
    rw [finrank_span_singleton hU0Ne] at hle
    omega
  have hDivMem : ∀ u ∈ U, u / u₀ ∈ adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} :=
    fun u hu => subset_adjoin _ _ ⟨u, hu, u₀, hUZeroMem, rfl⟩
  have hbot : adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} ≠ ⊥ := by
    intro hb
    have h1 := hDivMem u₁ hUOneMem
    rw [hb, mem_bot] at h1
    obtain ⟨c, hc⟩ := h1
    apply hu₁
    have hu : u₁ = c • u₀ := by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hU0Ne]
    rw [hu]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₀)
  set F₀ := adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} with hF₀
  obtain ⟨baseField, hfin⟩ := hL.auxB2 k F F₀ hbot
  have he : 2 ≤ finrank F₀ F := by
    have h1 : 0 < finrank F₀ F := Module.finrank_pos
    have hRankNeOne : finrank F₀ F ≠ 1 := fun h => hNonzero (finrank_eq_one_iff_eq_top.mp h)
    omega
  set D : Divisor2 k F := E + principalDivisor k u₀ with hD
  have hDEq : ∀ Q, D Q = E Q + Q.order3 u₀ := fun Q => by
    rw [hD, Finsupp.add_apply, principal_divisor_apply2 hL.finiteSupport2 hU0Ne]
  have hBoundBelow : ∀ u ∈ U, u ≠ 0 → ∀ Q : Place5 k F, -E Q ≤ Q.order3 u := fun u hu hu0 Q =>
    (Q.upperTail_iff_of_ne_zero hu0).mp ((hL.spaceMono k F E u).mp (hU hu) Q)
  have hDNonneg : ∀ Q, 0 ≤ D Q := fun Q => by
    rw [hDEq]
    have := hBoundBelow u₀ hUZeroMem hU0Ne Q
    omega
  have hWeightEq : D.indexWeight = E.indexWeight := by rw [hD, Divisor2.degree_add3, hL.gluingBound k F u₀ hU0Ne, add_zero]
  have hinj : Function.Injective (LinearMap.mulRight k u₀⁻¹ : F →ₗ[k] F) :=
    mul_left_injective₀ (inv_ne_zero hU0Ne)
  set V := U.map (LinearMap.mulRight k u₀⁻¹) with hV
  have hRankEq : finrank k V = finrank k U :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U)).symm
  have hMemF0 : ∀ v ∈ V, v ∈ F₀ := by
    rintro v ⟨u, hu, rfl⟩
    simpa [div_eq_mul_inv] using hDivMem u hu
  have hVLe : V ≤ riemannRochSpace2 k D := by
    rintro v ⟨u, hu, rfl⟩
    rw [hL.spaceMono k F]
    intro Q
    by_cases hu0 : u = 0
    · simp only [hu0, LinearMap.mulRight_apply, zero_mul]
      exact Or.inl rfl
    refine Or.inr ?_
    change -(D Q) ≤ Q.order3 (u * u₀⁻¹)
    rw [hL.existence3 k F Q _ _ hu0 (inv_ne_zero hU0Ne), Q.valuation_order_inv hL.existence3 hU0Ne, hDEq]
    have := hBoundBelow u hu hu0 Q
    omega
  obtain ⟨E₀, hEZero2, hEZeroBound, hRangeClosure⟩ := DivisorDescent.exists_base_divisor_of_effective F₀ hL D hDNonneg
  have hBound := DivisorDescent.finrank_le_of_descent_divisor F₀ hL D E₀ hEZeroBound V hMemF0 hVLe
  have hdim := hL.weightPos k F₀ E₀ hEZero2
  have hTwoMulLe : (2 : ℤ) * E₀.indexWeight ≤ finrank F₀ F * E₀.indexWeight :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) hEZero2
  rw [hRankEq] at hBound
  have hRankLe : (finrank k U : ℤ) ≤ finrank k (riemannRochSpace2 k E₀) := by exact_mod_cast hBound
  omega

end ArithmeticCore.ValuedFunctionFields.Pair
