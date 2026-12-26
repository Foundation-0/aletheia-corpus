/- Reading edition
Proves that a curve model whose transcendental coordinate has only finitely many
number-field specialisations avoiding a nonvanishing polynomial has genus at least two,
via a noninjectivity argument.
-/

import P.Arithmetic.C.CurveDifferentialsAndRegularSections
import P.Arithmetic.I.InfiniteSpecialisationsOnCubicModels
import P.Consequences.T.TwoChartIntegralBasisConstruction
import P.Consequences.T.TraceDualityByClearingDenominators
import P.Consequences.R.RegularDifferentialsFromTraceDuality
import P.Consequences.T.TwoChartRegularTraceDualBasis
import P.Consequences.I.IntegralBasisGenusAndChartCorollaries
import P.Consequences.C.CurveBaseChangeWithDerivationExtension
import P.Consequences.B.BaseChangeOfCurveModels
import P.Consequences.L.LocalEstimatesForRelativeHeightBounds
import P.Consequences.P.PeriodRepresentationAssembly
import P.Arithmetic.C.CurveForwardStepFromSpecialization
import P.Arithmetic.G.GenusSpecializationAssembly

noncomputable section

namespace ArithmeticCore.EffectiveSectionBounds

open Polynomial IntermediateField Module V V.Vojta ArithmeticResults.Curves2

theorem noninjectivity_of_bounded_family : PadicCubicGrowth.LowGenusModelExistence :=
  have h := integral_basis_corollaries_reduction exists_two_chart_integral_basis trace_dual_denominator_bounds (differential_basis_of_trace_duality trace_dual_denominator_bounds)
  PadicCubicGrowth.bounded_family_reduction h.2 fun k K _ _ _ _ f t y hf hd ⟨h1, h2, h3, h4⟩ => by
    have hn : (X ^ 2 - C f : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
    exact (h.1 k K f t y hf hd ⟨h1, h2, by simp [h3], by omega, by rw [hn, h4]⟩).2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem two_le_genus_of_finite_specialisations [CharZero k] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    [Algebra k L] (h : IsCurveFunctionField k K) {ι : Type} [Fintype ι] (x : ι → K) (i₀ : ι) (hx : Transcendental k (x i₀))
    (ρ : MvPolynomial ι ℤ) (hρ : MvPolynomial.aeval x ρ ≠ 0) (fin : ∀ (F : Type) [Field F] [NumberField F],
      {z : ι → F | Specialises2 x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Finite) : 2 ≤ genus2 k K := by
  by_contra! lt
  obtain ⟨𝓑, hB, -⟩ := exists_two_chart_integral_basis k K h _ hx
  have := PadicCubicGrowth.bounded_family_reduction.finite_dimensional_of_transcendental2 h _ hx
  have : CharZero k⟮x i₀⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨u, hu⟩ := Field.exists_primitive_element k⟮x i₀⟯ K
  have int : IsIntegral k⟮x i₀⟯ u := Algebra.IsIntegral.isIntegral u
  obtain ⟨G, -, deg, root⟩ := exists_bivariate_relation_of_minpoly_degree hx int
  have hG : importedIsModel G (x i₀) u := ⟨hx, by rw [← adjoin_simple_adjoin_simple, hu, restrictScalars_top], root,
    deg ▸ minpoly.natDegree_pos int, by rw [deg, ← adjoin.finrank int, hu, finrank_top']⟩
  obtain ⟨E, _, _, _, _, emb, hE, adj, lin, hLast⟩ := curve_base_change_with_derivations k K L h
  obtain ⟨D, D₁, D₂⟩ := hLast 0 𝓑.D
  have hGE := CurveBaseChangeProperties.curveModel_map_of_base_change emb lin hE adj D (fun c => by rw [D₁]; simp) 𝓑.D D₂ (hB ▸ 𝓑.hTrans4) hG
  obtain ⟨Γ, hΓ⟩ := HankelDeterminantsAndCurves.genus_specialization_reduction (integral_basis_to_regular_dual_basis exists_two_chart_integral_basis trace_dual_denominator_bounds) (differential_basis_of_trace_duality trace_dual_denominator_bounds) embedInterval
    HankelDeterminantsAndCurves.forward_step k K G _ u h hG
  let z : RationalPoint2 k L := ⟨⊤, (algebraMap k L).comp (⊤ : Subring k).subtype⟩
  have eq : genus2 L E = genus2 k K := hΓ L z ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩ E _ _
    (by rw [CurveBaseChangeProperties.spec_eq_map_of_val_const z fun c => by simp [RationalPoint2.val, z]]; exact hGE)
  have val : ∀ H : MvPolynomial ι ℤ, MvPolynomial.aeval (fun i => emb (x i)) H = emb (MvPolynomial.aeval x H) :=
    fun H => (MvPolynomial.comp_aeval_apply x emb.toRingHom.toIntAlgHom H).symm
  obtain ⟨F, hF, inf⟩ := exists_infinite_number_field_specialisations (noninjectivity_of_bounded_family L E hE (show genus2 L E ≤ 1 by omega) (curve_points_nonempty hE))
    (fun i => emb (x i)) i₀ hGE.transcendental ρ (by rw [val]; simpa using hρ)
  have : NumberField F := @NumberField.mk F _ _ hF
  exact inf ((fin F).subset fun z hz => ⟨fun H hH => hz.1 H (by rw [val, hH, map_zero]), hz.2⟩)

theorem transcendental_specialisation_criterion : TwoIndependentDifferentials := by
  intro k K _ _ _ _ _ ι _ x i ρ hC ht hρ fin
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) := Algebra.IsAlgebraic.trans ℚ k _
  obtain ⟨𝓑, hB, -⟩ := exists_two_chart_integral_basis k K hC _ ht
  obtain ⟨s₁, s₂, h⟩ := PointHeightBoundReduction.exists_nonproportional_differentials (differential_basis_of_trace_duality trace_dual_denominator_bounds) 𝓑
    (two_le_genus_of_finite_specialisations (AlgebraicClosure k) hC x i ht ρ hρ fin)
  rw [← hB]
  exact ⟨𝓑.D, s₁, s₂, 𝓑.hTrans4, h⟩

end ArithmeticCore.EffectiveSectionBounds
