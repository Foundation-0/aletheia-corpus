/- Reading edition
Constructs auxiliary integral data for a finite family of nonzero elements and combines
logarithmic derivative estimates to derive controlled residue bounds.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.S.SupportedSubalgebraAndDerivativeBounds
import P.UniformPoints.L.LogarithmicJacobianResidueBounds

set_option autoImplicit false
namespace UniformPoints2.PolynomialValuationComparison.C
open IntermediateField Set UniformBounds2 DerivationHeights.Frame2.J UniformPoints2.W UniformPoints2.ValuationBoundAssembly.W
open BoundContext (Over)

theorem exists_growth_data_of_uniform_approximation (uniformApproximationBound : UniformPoints2.W.UniformApproximationBound) (level2 : UniformBounds2.uniformGeneralTypeBound) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {u : σ → K}
    {E : σ → Derivation k K K} (f : TranscendenceBasisWithDualDerivations u E) {T : Finset K} (hZeroNotMem3 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ hGrowthLe2 k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := uniformApproximationBound
  have f' := dual_basis_reindex f (Fintype.equivFin σ).symm
  obtain ⟨s, θ, a, b, d, e, g⟩ := exists_primitive_element_and_height_bound level2 f' T
  obtain ⟨Ξ, -, -, hXi⟩ := hc s _ k K _ θ T ⟨a, f'.tb, b, d, e, hZeroNotMem3, fun t m => g t (by simpa using m)⟩
  obtain ⟨A, β, h, -, m, ⟨p, q, D, hIntegralCoords, r⟩⟩ := hXi O o
  exact ⟨A, β, h ∘ Fintype.equivFin σ, m, ⟨p.1, p.2.1, fun i => p.2.2 _⟩, fun O o m v t ht => q O o m v t (ht.imp_right fun x => range_comp_subset_range _ _ x),
    _, dual_basis_reindex hIntegralCoords _, fun i => r _⟩

theorem controlled_residue_of_log_bounds (uniform_flag_bound_of_step : UniformPoints2.W.UniformApproximationBound) (supportFromAdaptedValuations : UniformPoints2.W.SupportFromAdaptedValuations) (hValuationCancellation : UniformPoints2.W.ValuationCancellation) (supported_log_derivative_bounds : UniformPoints2.W.LocalApproximationEstimates) (hDegreeWitness2 : UniformPoints2.chartWronskianProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (dichotomy3 : UniformBounds2.jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends)
    (coordBounds : UniformBounds2.localJacobianBoundProperties) (level2 : UniformBounds2.uniformGeneralTypeBound) (log : UniformBounds2.JacobianOrPowerRatioBasis) : UniformPoints2.C.ResidueSectionRestriction := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ _ lo cs f d p reduceInteger f' A μ g m m0 ⟨_, _, ⟨hFixed, D, hIntegralCoords, hDerivIntegral⟩, hOver, only⟩ ⟨T, hT⟩ one castIntegralMatrix
  obtain rfl : D = E := (hDualDerivations k L f.fg σ u f.tb).1.unique hIntegralCoords f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have u0 := f.tb.1.ne_zero i
  have int : IntegralOverPlaces k A (u i ^ (m + 1) * g) := supportFromAdaptedValuations k L f.fg σ u D f A (TranscendenceHeights.W.isAlgebraic_adjoin_of_isTranscendenceBasis f.tb hFixed) _ fun U pa => by
    have hBound := fun a => (hValuationCancellation k L f.fg σ A U (D a) pa).1 (supportedSubalgebra k A) (fun b => supported_on_of_mem) (adjoin_supported_subalgebra_eq_top f.tb hFixed)
    obtain ⟨hGenerator5, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := hAdaptedBasisProps k L f.fg σ U t j dt
    have hSpec := (hDegreeWitness2 k L f.fg σ u D f U u o.2 ⟨fun j => hGenerator5 _ (hFixed j), D, f, fun a => hBound a fun x hx => ⟨hx U o.2 hGenerator5, hDerivIntegral a x hx⟩⟩).2.1
    simp only [jacobian_eq_one_of_dual3 f, map_one, one_pow, mul_one] at hSpec
    have a := bound_one_of_inv_height (castIntegralMatrix U o π q)
    rcases ((U.valuation_le_one_iff _).2 (hGenerator5 _ (hFixed i))).eq_or_lt with e | l
    · rw [one U o hGenerator5 e, sub_ceil_div_one_eq_zero, pow_zero, mul_one, hSpec] at a
      exact mul_mem (pow_mem (hGenerator5 _ (hFixed i)) _) ((U.valuation_le_one_iff _).1 a)
    · refine (U.valuation_le_one_iff _).1 (le_trans ?_ ((hSpec _ _ _).1 (bound_full_uniformizer_power q a)))
      rw [mul_comm, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (q.2.2 _ l) _)
  have hOver2 : Over k O := fun c => (cs c).1
  refine ⟨fun U n o => ?_, int O hOver2 hOver, fun P o π q => ?_⟩
  · have pl : (∀ a ∈ A, a ∈ U) → HasLogJacobianValuationBound D U 1 (u i)⁻¹ 1 := fun hGenerator5 => (height_conductor_bound_inv_or_coordinate hDualDerivations hAdaptedBasisProps dichotomy3 shiftDerivation f o fun j => hGenerator5 _ (hFixed j)).resolve_right fun x => n (only U hGenerator5 x)
    refine ⟨fun π q => ?_, pl⟩
    rw [succ_sub_ceil_div_self]
    by_cases hGenerator5 : ∀ a ∈ A, a ∈ U
    · have := ((pl hGenerator5).pow (m + 1)).smul (g' := u i ^ (m + 1) * g * π ^ m) (γ' := 1) (by
        rw [one_pow, mul_one, U.valuation_le_one_iff]
        exact mul_mem (int U o.2 hGenerator5) (pow_mem ((U.valuation_le_one_iff _).1 q.2.1.le) _))
      rwa [mul_one, mul_comm, mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ u0)] at this
    · obtain ⟨a, x⟩ := not_forall.1 hGenerator5
      obtain ⟨ha, x⟩ := Classical.not_imp.1 x
      exact bound_cancel_nonintegral_factor q x (bound_coordinate_mul_of_inv_height (bound_full_uniformizer_power q (castIntegralMatrix U o π q)) ⟨a, ha⟩)
  rw [succ_sub_ceil_div_self]
  obtain ⟨Q, hQ⟩ := comp φ P
  have hOverQ2 : Over k Q := fun c => (hQ _).2 ⟨(cs c).1, (cs c).2 ▸ o.2 c⟩
  have hPiMem : π ∈ P := (P.valuation_le_one_iff _).1 q.2.1.le
  by_cases hAllInPrime : ∀ a ∈ A, a ∈ Q
  · refine bound_of_integral_coordinates f' (fun j => ?_) (mul_mem ((hQ _).1 (int Q hOverQ2 hAllInPrime)).2 (pow_mem hPiMem _))
    obtain ⟨j, rfl⟩ := ε.surjective j
    exact (reduceInteger j).2 ▸ ((hQ _).1 (hAllInPrime _ (hFixed j.1))).2
  obtain ⟨a, x⟩ := not_forall.1 hAllInPrime
  obtain ⟨ha, x⟩ := Classical.not_imp.1 x
  classical
  obtain ⟨B, β, h, hSub, hHeightBound⟩ := exists_growth_data_of_uniform_approximation uniform_flag_bound_of_step level2 f (Finset.notMem_erase 0 T) hOverQ2
  obtain ⟨D', hDPrime, -⟩ := hHeightBound.shiftDerivation
  have hFact := ((hDualDerivations k L f.fg σ h hDPrime.tb).2 u D f).1
  have H : IntegralOverPlaces k B (a * g * ((∏ j, h j) / map_log_jacobian_det D h) ^ (m + 1)) := supportFromAdaptedValuations k L f.fg σ u D f B (TranscendenceHeights.W.isAlgebraic_adjoin_of_isTranscendenceBasis hDPrime.tb hHeightBound.mem.2.2) _ fun U pa => by
    obtain ⟨c1, c2⟩ := (supported_log_derivative_bounds k L f.fg σ h D' hDPrime _ B β hHeightBound).2 U pa
    obtain ⟨HasOptimalBound, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := hAdaptedBasisProps k L f.fg σ U t j dt
    rcases ((U.valuation_le_one_iff _).2 (HasOptimalBound _ hHeightBound.mem.1)).eq_or_lt with e | l
    · have b := bound_coordinate_mul_of_inv_height (castIntegralMatrix U o π q) ⟨a, ha⟩
      rw [hT U o fun t m => ?_, sub_ceil_div_one_eq_zero, pow_zero, mul_one, (hDegreeWitness2 k L f.fg σ u D f U h o.2 (c1 e)).2.1, one_mul, ← map_pow,
        ← TranscendenceHeights.W.div_mem_iff_valuation_le_of_ne_zero (pow_ne_zero _ hFact)] at b
      · rw [div_pow, mul_div_left_comm]
        exact mul_mem (pow_mem (prod_mem fun j _ => HasOptimalBound _ (hHeightBound.mem.2.2 j)) _) b
      · by_cases z : t = 0
        · exact z ▸ U.zero_mem
        · exact (U.valuation_le_one_iff _).1 (hHeightBound.unit U o.2 HasOptimalBound e t (Or.inl (Finset.mem_erase.2 ⟨z, m⟩))).le
    · exact size2 hDualDerivations hAdaptedBasisProps coordBounds f hDPrime dt (c2 l) fun π q => (mul_assoc a g _).symm ▸ bound_coordinate_mul_of_inv_height (bound_full_uniformizer_power q (castIntegralMatrix U o π q)) ⟨a, ha⟩
  obtain ⟨hQMem12, HP⟩ := (hQ _).1 (H Q hOverQ2 hSub)
  obtain ⟨r, hr2, hr⟩ := exists_residue_jacobian_conductor_bound hDualDerivations hAdaptedBasisProps dichotomy3 shiftDerivation log φ lo ε cs f d p reduceInteger f' (fun b => ((hQ _).1 (hSub _ (hHeightBound.mem.2.2 b))).1) hDPrime.tb.1.ne_zero
  refine bound_cancel_nonintegral_factor q (a := φ ⟨a, hOver a ha⟩) (fun y => x ((hQ a).2 ⟨_, y⟩)) ?_
  have := ((hr P π o q).pow (m + 1)).smul (γ' := 1) (by rw [one_pow, mul_one]; exact (P.valuation_le_one_iff _).2 HP)
  rw [mul_one, mul_pow, ← mul_assoc, ← map_pow, ← map_mul] at this
  rw [← mul_assoc, ← map_mul]
  convert this using 3
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hDPrime.tb.1.ne_zero j
  refine Subtype.ext (show a * (u i ^ (m + 1) * g) = a * g * ((∏ j, h j) / map_log_jacobian_det D h) ^ (m + 1) * (r : L) ^ (m + 1) from ?_)
  rw [hr2, mul_assoc _ _ (_ ^ _), ← mul_pow, mul_left_comm _ (u i), div_mul_div_cancel₀ hFact, div_self P0]
  ring

end UniformPoints2.PolynomialValuationComparison.C
