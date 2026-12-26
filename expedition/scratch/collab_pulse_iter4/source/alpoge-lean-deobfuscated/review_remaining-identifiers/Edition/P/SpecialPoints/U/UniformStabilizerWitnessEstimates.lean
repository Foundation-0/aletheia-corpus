/- Reading edition
Combines chart, valuation, integral vector and polynomial perturbation estimates to obtain
a uniform bound for the prescribed stabilizer witnesses.
-/

import P.SpecialPoints.B.BoundedChartLeftInverses
import P.PureShimura.E.EffectiveScheduleBoundsForSeparation
import P.SpecialPoints.E.EffectiveStabilizerBoundFramework

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveBounds3
open PureShimura2 Setup6 Matrix Metric GeometricPointStabilizers GeometricPointStabilizers.bigN
local notation "natPolynomialX" => (Polynomial.X : Polynomial ℕ)

theorem chart_perturbation_estimate {R a k c₁ c₂ : ℕ} (exists_model_with_given_periods : ScaleAtLeast65536 R) (overflow_le_bucket_capacity : F.SpecialLieStructure) {D : Datum2} {C : D.ThetaFamilyData} (c : FunctionalTranscendence.ThetaCoordinateChange D) (st : rowSchedule (fun _ : True => exists_big_bound c) k)
    (hInvU : witnessRelation (fun h : uniformPointStabilizerBound => exists_basis_certificates (D := D) h) c₁ c₂) (_ : c₁ ≤ R) (_ : c₂ ≤ R) (pr : matrixEntryBoundAtPoint D R) (normalize_permutation_endpoints : ValuationMatrixBounds.ThetaChartAnalyticBound a R C)
    (finalCost : hasBoundedCoords ℂ a c.B) (hyPos : ‖D.y₀‖ ≤ a) : ∃ k₁ ≤ A 30 R, 1 ≤ k₁ ∧ IsGenericPair C k k₁ R := by
  have : R ≤ R := le_rfl
  have hRPos : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) exists_model_with_given_periods)
  obtain ⟨e, e1, he⟩ := exists_aeval_power_bound (((natPolynomialX * (R * (1 + R * (1 + natPolynomialX))) ^ R + 1 + 3) ^ c₁ + 2) ^ c₂ +
    (natPolynomialX * (R * (1 + R * (1 + natPolynomialX))) ^ R + 1 + 3) ^ c₁ + (1 + R * (1 + natPolynomialX)) + R * (natPolynomialX + R))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e + 1, Setup6.ad exists_model_with_given_periods (e1.trans (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods)) (constantLift exists_model_with_given_periods (by decide)), e.succ_pos, fun y V B X hXSpec o d hInputBound hAuxBound dp => ?_⟩
  replace he := (he X hInputBound).trans (pow_le_pow_right₀ (by linarith) (e.le_add_right 1))
  generalize X ^ (e + 1) = Z at he ⊢
  obtain ⟨v, v2⟩ := ((overflow_le_bucket_capacity D V y o).2.1 B).1 d
  obtain ⟨K, v1, s0⟩ : ∃ K : ℕ, (∀ i j, |(v i j : ℝ)| ≤ K) ∧ K ≤ X * (R * (1 + R * (1 + X))) ^ R + 1 :=
    ⟨_, fun i j => (pr V y B v o v2 i j).trans (Nat.le_ceil _), (Nat.ceil_lt_add_one (mul_nonneg B.cast_nonneg ValuationMatrixBounds.growth_pos.le)).le.trans (by
      unfold ValuationMatrixBounds.bracket2; gcongr)⟩
  obtain ⟨n, t, t1, t2, hTranslationSpec, hTranslationBound⟩ := hInvU V y K o (rowSpans_of_integral o d.1 (fun i j => by exact_mod_cast v1 i j) v2.2)
  generalize X * (R * (1 + R * (1 + X))) ^ R + 1 = P at s0 he
  have s1 : (((K + 3) ^ c₁ : ℕ) : ℝ) ≤ (P + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((P + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have hRMulAddNonneg : 0 ≤ R * (X + R) := mul_nonneg hRPos.le (by linarith)
  have hNormYNonneg := norm_nonneg y
  have hBTwoNonneg : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have hYNonneg : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have hAddOneLeExp := Real.add_one_le_exp Z
  refine ⟨Y, by linarith, st _ _ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) hTranslationSpec hTranslationBound fun g hgMem hg => ?_⟩
  obtain ⟨i₀, I, -, -, hIndexSpec, hSetSpec, hEndpointBound⟩ := normalize_permutation_endpoints c finalCost _ ⟨EntrywiseAnalyticAt.P.base_point_mem_domain, hyPos⟩ g _ hgMem rfl
  have r : (Real.exp Z)⁻¹ ≤ (ValuationMatrixBounds.productNorm C (g *ᵥ D.y₀) / R) ^ R := by
    rw [hg, ← Real.exp_neg]
    refine (Real.exp_le_exp.2 (by linarith : -Z ≤ R * (-X - R))).trans ((Real.exp_nat_mul _ _).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _))
    rw [Real.exp_sub]
    exact div_le_div₀ ((Real.exp_pos _).le.trans dp) dp hRPos (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact ⟨i₀, I, hIndexSpec.mono (ball_subset_ball r), fun v m => (hSetSpec v (ball_subset_ball r m)).2, r.trans hEndpointBound⟩

theorem size_at_most_of_bounded_datum2 {D : Datum2} {R : ℕ} (s : isBoundedDatum D R) : Setup6.SizeAtMost2 D R :=
  ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩

theorem uniform_stabilizer_witness_bound (idealUnit : Siegel2.F.domainAutomorphismProperties) (overflow_le_bucket_capacity : F.SpecialLieStructure) (fr : EffectiveStabilizerBounds.explicitStabilizerConstants) (el : EffectiveStabilizerBounds.uniformPointStabilizerBound) (ke : EffectiveStabilizerBounds.AuxiliaryDimensionWitnessBound) (pi : EffectiveStabilizerBounds.reductionStabilizerBound) (auxInput5 : BoundedStabilizerConstant)
    {F : ℕ → ℕ} {S : Scheme2} (g : MonotoneWithAckermannLowerBound F)
    (nm : ExplicitInequalities2 F S) (cn : ValuationMatrixBounds.ProjectiveThetaImageInvariance F) (ch : ValuationMatrixBounds.PeriodCoordinateTopology F) (hCont10 : ValuationMatrixBounds.QuadraticFormGrowthAtPeriodPoints F) (p0 : uniformIntegralVectorBound F) (zero_add_shift_eq_mixed_add_zero : ValuationMatrixBounds.growthProp F S) (normalize_permutation_endpoints : ValuationMatrixBounds.UniformThetaChartAnalyticBounds F S) :
    UniformSeparatingFormsBound S (hxPolar F) := fun D R b s l => by
  have exists_model_with_given_periods := s.1
  have hSizeInput := s.2.1.1
  have s' := ValuationMatrixBounds.bounded_datum_iterate g s
  obtain ⟨c, finalCost, -⟩ := (ValuationMatrixBounds.forAllPeriodPoints.at ch g s 0 1).1
  obtain ⟨k, hKSpec, st⟩ := coord_change_schedule_bound (s' 9).1 c (s' 9).2.1.1 ((chart_dimension_le c).trans (s' 9).2.1.1) (chart_witnesses_of_bounded_matrix (s' 1) c finalCost (ValuationMatrixBounds.A_iterate_le_iterate g R))
    (ValuationMatrixBounds.forAllPeriodPoints.at cn g s 0 9).2 fun i j => (K.everyAtom.algebraic_height_properties _ _ (finalCost (i, j, ()))).1.trans (by
      exact_mod_cast (Setup6.ad (s' 1).1 (j := 0) le_rfl (constantLift (s' 1).1 (by decide))).trans (ValuationMatrixBounds.A_iterate_le_iterate g R))
  obtain ⟨c₁, a1, h1⟩ := pi ke D _ (s' 2).1 (size_at_most_of_bounded_datum2 (s' 2)) (ValuationMatrixBounds.forAllPeriodPoints.at p0 g s 0 2)
  obtain ⟨c₂, a2, h2⟩ := el D _ (s' 2).1 (size_at_most_of_bounded_datum2 (s' 2)) ((auxInput5 _ _ (s' 1).1 (le_trans (show _ ≤ A 9 R from by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply mu exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods) (g.le R))).imp
    fun _ h => ⟨h.1.trans (ValuationMatrixBounds.A_iterate_le_iterate g R), h.2⟩)
  obtain ⟨k₁, hIndexBound, hLower, nd⟩ := chart_perturbation_estimate (s' 9).1 overflow_le_bucket_capacity c st (combine_reduction_stabilizer_schedules h1 h2) (a1.trans (ValuationMatrixBounds.A_iterate_le_iterate g R)) (a2.trans (ValuationMatrixBounds.A_iterate_le_iterate g R))
    (ValuationMatrixBounds.forAllPeriodPoints.at (uniform_matrix_entries_of_valuation g hCont10) g s 0 9) (ValuationMatrixBounds.forAllPeriodPoints.at normalize_permutation_endpoints g s 1 9) finalCost (ValuationMatrixBounds.forAllPeriodPoints.at hCont10 g s 0 1).2.1
  exact (separating_forms_schedule_bound (s' 13).1 idealUnit (fun e => (fr e).2.1) (hKSpec.trans (ValuationMatrixBounds.A_iterate_le_iterate g R)) (hIndexBound.trans (ValuationMatrixBounds.A_iterate_le_iterate g R)) hLower (s' 13).2.1.1
    ((scale2 exists_model_with_given_periods (killing_det_le_ack exists_model_with_given_periods (size_at_most_of_bounded_datum2 s)) (constantLift exists_model_with_given_periods (by decide))).trans (ValuationMatrixBounds.A_iterate_le_iterate g R (i := 0)))
    ((nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) exists_model_with_given_periods⟩).r.trans (J.ground_iterate_mono_count g (a := 1) (by decide) R)) (ValuationMatrixBounds.forAllPeriodPoints.at zero_add_shift_eq_mixed_add_zero g s 0 9) nd).imp
      fun _ h => ⟨h.1.trans ((ValuationMatrixBounds.A_iterate_le_iterate g R (k := 18)).trans (ValuationMatrixBounds.iterate_le_of_scale_le g l)), h.2⟩
end PureShimuraBounds2.EffectiveBounds3
