/- Reading edition
Proves that normalized theta points admit characteristic choices with no homogeneous
relations, and records a transcendence-type bound for level four theta values.
-/

import P.Periods.G.GeneralPipelineStatements
import P.Periods.T.ThetaRelationsAnnihilateJets
import P.Periods.T.ThetaHeightAtDivisionPoints
import P.Periods.S.SimultaneousThetaTorsionNonvanishing
import P.Periods.T.ThetaTangentMinorsAndEvenLevelSeparation

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem ConcreteEstimates ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open scoped Polynomial AlgebraicGeometry

namespace ThetaDependence

open MvPolynomial

theorem dependent [Algebra AlgNumbers ℂ] {G M : ℕ} {L : ComplexSubfield} [NumberField L] (z : AlgebraicThetaPoint G M L) (hz : z.i = base_proof L)
    (M₀ : M ≠ 0) (hM : 4 * (relationDegree2 G 4).factorial ∣ M) : HasTranscendenceBound (levelFourTheta z.Ω) G := by
  intro e
  set d := relationDegree2 G 4
  have hN : Even 4 := by decide
  obtain ⟨Q, hQHomog, hQ, hv⟩ := PolyIntegerPoints.exists_homogeneous_chart_numerator z.siegelProof hN four_ne_zero e
  obtain ⟨ρ, rfl⟩ := PolyIntegerPoints.exists_monomial_expansion4 d Q hQ
  obtain ⟨y, hy⟩ : ∃ y, eval y (∑ m, C (ρ m) * ∏ j, X (m j) : MvPolynomial _ ℂ) ≠ 0 := by
    by_contra! h
    exact hQHomog (MvPolynomial.funext fun y => by simpa using h y)
  choose x hx hh using theta_height_at_division_points G 4 M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  have value : ∀ (w : (Fin d → Option (Option (Fin G))) → ℂ) l,
      ∑ m, w m * ∏ j, trivialAbelianVariety 4 z.Ω (scaledShiftPoint M l) (e (m j)) = 0 ↔
        ∑ m, w m * z.i (∏ j, x l (e (m j))) = 0 := fun w l => by
    obtain ⟨c, c0, hc⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * z.i _), Finset.mul_sum, hc]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  obtain ⟨v, v1, v2, -, -⟩ := PolyIntegerPoints.exists_bounded_kernel_separator z.i (fun l (m : Fin d → _) => ∏ j, x l (e (m j)))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (PolyIntegerPoints.logHeight_prod_le_sum fun _ => x l ∘ e).trans (by
      simpa using mul_le_mul_of_nonneg_left ((logHeight_comp_le _ _).trans (hh l)) d.cast_nonneg))
    (fun m => ∏ j, y (m j)) ρ (fun l => (value ρ l).1 (by simpa using hv (scaledShiftPoint M l))) (by simpa using hy)
  refine ⟨∑ m, C (algebraMap L AlgNumbers (v m)) * ∏ j, X (m j), d, fun hP => v2 ?_, ?_, fun b => ?_⟩
  · have := congrArg (aeval y) hP
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, map_zero] at this
    simpa [hz, base_proof] using this
  · exact IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X AlgNumbers (m j)) _
  · have := PolyIntegerPoints.relation_extends_from_torsion simultaneous_torsion_nonvanishing z.siegelProof hN M₀ hM e (fun m => z.i (v m))
      (fun l => (value _ l).2 (by simpa using congrArg z.i (v1 l))) ((4 : ℝ) • b)
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, Function.comp_apply]
    simpa [hz, base_proof, levelFourTheta, scaledThetaCoordinate] using this

end ThetaDependence

theorem independent_chars_exist : independentCharsStatement := by
  intro _ G M L _ z hz M₀ hM
  refine ⟨?_, ThetaDependence.dependent z hz M₀ hM⟩
  exact PolyIntegerPoints.exists_algebraically_independent_selection (p := trivialAbelianVariety 4 z.Ω) (jetMatrix 4 z.Ω) (PolyIntegerPoints.theta_simultaneous_nonvanishing z.siegelProof (by decide) id)
    (fun n Q => relation_gradient_kernel G 4 n z.Ω Q z.siegelProof)
    fun a => Function.ne_iff.1 (even_level_theta_tangent_nonzero four_ne_zero (by decide) z.Ω z.siegelProof a)

end PeriodLatticeRealization.UniformExplicitBoundsForm
