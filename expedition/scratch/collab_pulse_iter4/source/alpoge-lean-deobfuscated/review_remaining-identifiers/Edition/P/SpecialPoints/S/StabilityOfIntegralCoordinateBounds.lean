/- Reading edition
Shows that integral coordinate conditions persist under automorphisms, weaker constants
and nearby domain points, and controls bounds under matrix inversion and multiplication.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.C.ConnectedCoverSubgroupGeneration
import P.PureShimura.S.StructureMatrixOrbitFiniteness
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.LocalCoordinateBounds
open PureShimura2 PureShimura2.Datum2 PureShimura2.L Matrix Filter Topology
open Siegel2 (intMatrixToReal2 LaurentPoly)
variable {D : Datum2} {P γ : IntGL D.n} {c c' : ℝ} {y : Vec2 D.n ℝ} {n a b k : ℕ} {F : ℕ → ℕ}

theorem red_act (a : IsAut2 D.L D.y₀ γ) (h : D.IntegralChangeOfBasis P c y) : D.IntegralChangeOfBasis (γ * P) c (act2 γ y) := ⟨PrimeFiltrationFamily.arithmetic_action_mem_domain a h.1, h.2.imp fun χ w => by
  have i := (cast_integral_matrix_inv_products (R := ℝ) γ).1
  have k := (R.isHom_intMatrixToReal a.1).killingMatrix2 i
  have t := (R.isHom_intMatrixToReal a.1).twistMatrix (y := y) i
  convert w using 1
  change (hgZero2 ℝ (γ * P))ᵀ * -(killingMatrix2 D.L ℝ * twistMatrix D.L (intMatrixToReal2 _ *ᵥ y)) * hgZero2 ℝ (γ * P) = (hgZero2 ℝ _)ᵀ * -(killingMatrix2 D.L ℝ * twistMatrix D.L y) * hgZero2 ℝ _
  rw [t, cast_integral_matrix_mul]
  nth_rewrite 2 [← k]
  simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, intMatrixToReal2]
  rw [← mul_assoc (hgZero2 ℝ _⁻¹), (cast_integral_matrix_inv_products _).2, one_mul]⟩
theorem integral_basis_change_mono (h : D.IntegralChangeOfBasis P c y) (l : c' ≤ c) : D.IntegralChangeOfBasis P c' y := ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j =>
  (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun m => (mul_le_mul_of_nonneg_right l
    (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 m)⟩⟩
theorem eventually_integral_basis_change (h : D.IntegralChangeOfBasis P c y) (c0 : 0 < c') (l : 2 * c' ≤ c) : ∀ᶠ y' in 𝓝[D.X] y, D.IntegralChangeOfBasis P c' y' := by
  obtain ⟨χ, -, p, a, b⟩ := h.2
  have hAdContinuous : Continuous (ad D.L ℝ) := (adLinear D.L ℝ).continuous_of_finiteDimensional
  have t : Continuous fun y => (hgZero2 ℝ P)ᵀ * D.twistedKillingForm y * hgZero2 ℝ P := (continuous_const.matrix_mul (continuous_const.matrix_mul
    (continuous_const.add ((hAdContinuous.pow 2).const_smul (2 : ℝ)))).neg).matrix_mul continuous_const
  filter_upwards [self_mem_nhdsWithin,
    eventually_entry_and_quadratic_bounds_of_tendsto (fun i j => ((t.matrix_elem i j).tendsto y).mono_left nhdsWithin_le_nhds) c0 l p a b] with x m u
  have s : (D.twistedKillingForm x).IsSymm := (PrimeFiltrationFamily.twisted_killing_posDef m).1
  exact ⟨m, χ, by rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, s.eq, Matrix.mul_assoc], p, u⟩
theorem matrix_pair_bound_inv {P : IntGL n} (h : CellAssignment a P) : CellAssignment a P⁻¹ := fun i j => (h i j).symm
theorem matrix_pair_bound_mul {P Q : IntGL n} (h : CellAssignment a P) (h' : CellAssignment b Q) (l : n * (a * b) ≤ k) : CellAssignment k (P * Q) := fun i j =>
  ⟨partitionEntropy (by rwa [Fintype.card_fin]) (fun i j => (h i j).1) (fun i j => (h' i j).1) i j,
    partitionEntropy (by rwa [Fintype.card_fin, mul_comm b]) (fun i j => (h' i j).2) (fun i j => (h i j).2) i j⟩
theorem one_of_one_le2 (h : 1 ≤ a) : CellAssignment a (1 : IntGL n) := fun i j => by
  rw [inv_one, and_self, Units.val_one, one_apply]
  split_ifs <;> simp [h]

theorem reduce2 (g : MonotoneWithAckermannLowerBound F) (hClosedCriterion : ArithmeticActionClosedSetCriterion F) (hShiftLemma : ProjectionEntryBoundsAtPeriodPoints F) : AdaptedPolynomialBasis (hxPolar F) := fun D R s => by
  obtain ⟨e1, e2, -⟩ := forAllPeriodPoints.at hClosedCriterion g s 0 1
  obtain ⟨-, -, hPeriodBound, hPeriodSpec⟩ := forAllPeriodPoints.at hClosedCriterion g s 2 3
  have hBase := (bounded_datum_iterate g s 1).1
  have l : 2 * F^[1] R ≤ F^[2] R := (Setup6.segmentProfile hBase (j := 0) (Setup6.constantLift hBase (by decide)) le_rfl).trans (A_iterate_le_iterate g R)
  have hRLeIterTwo : R ≤ F^[2] R := J.ground_iterate_mono_count g (a := 0) (by decide) R
  have hIterTwoLeIter : F^[2] R ≤ hxPolar F R := iterate_le_of_scale_le g le_rfl
  have hAckLeIter : A 4 (F^[3] R) ≤ hxPolar F R := (A_iterate_le_iterate (k := 4) g R).trans (iterate_le_of_scale_le g le_rfl)
  obtain ⟨B, ⟨nb, -⟩, -⟩ := bounded_datum_iterate g s 3
  have hShiftLemma := hShiftLemma D R _ s (J.ground_le_iterate99 g R)
  generalize F^[1] R = r at e1 e2 hBase l
  generalize F^[2] R = r' at hPeriodBound hPeriodSpec l hRLeIterTwo hIterTwoLeIter
  generalize F^[3] R = b at hPeriodBound hPeriodSpec hAckLeIter B nb
  generalize hxPolar F R = x at hIterTwoLeIter hAckLeIter hShiftLemma ⊢
  have hrPos : (0 : ℝ) < r := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) hBase)
  have r1 : (2 : ℝ) * r ≤ r' := by exact_mod_cast l
  have r2 : (0 : ℝ) < r' := by linarith
  have hbPos : 0 < b := lt_of_lt_of_le (by decide) B
  have hBoundedPreds := Setup6.segmentProfile B (j := 0) le_rfl le_rfl
  have hScalarsFormula := Setup6.scale2 B hBoundedPreds (Setup6.standardProductBasis le_rfl)
  have hProductLeX : D.n * ((b * b) ^ (b + 1) * (b * b) ^ b) ≤ x :=
    (Setup6.segmentProfile B (Setup6.standardProductBasis nb) (Setup6.segmentProfile B (Setup6.scale2 B hBoundedPreds (Setup6.ad B (j := 0) le_rfl hbPos)) hScalarsFormula)).trans hAckLeIter
  have hPowLeX : (b * b) ^ b ≤ x := (Setup6.up hScalarsFormula).trans hAckLeIter
  have hCongruenceMem : ∀ {M γ}, γ ∈ D.level2 M → IsAut2 D.L D.y₀ γ := fun h => (((canonical_heights_holds3 D _).1 _).1 h).1
  have hScaled := fun y m => (e1 y m).imp fun P u => eventually_integral_basis_change (c' := 1 / r') u (by positivity) (by
    rw [mul_one_div, div_le_div_iff₀ r2 hrPos]; linarith)
  have hRescaled := integral_basis_change_mono e2 (one_div_le_one_div_of_le hrPos (by linarith : (r : ℝ) ≤ r'))
  have key := fun M m0 m => (hPeriodSpec M m0 m).elim fun f u => bounded_generators_of_connected_cover (Γ := D.level2 M) isPreconnected_connectedComponentIn (fun _ _ h => h.1)
    hScaled hRescaled (fun γ h y => ⟨_, fun _ => red_act (hCongruenceMem h)⟩) f u (Z := fun k => CellAssignment ((b * b) ^ k))
    (fun _ => one_of_one_le2 (Nat.pow_pos (Nat.mul_pos hbPos hbPos))) fun k Q P P' y w u v => matrix_pair_bound_mul w (hPeriodBound P P' y u v)
      ((Nat.mul_le_mul_right _ nb).trans_eq (by ring))
  refine ⟨fun y m => ?_, hShiftLemma, fun M m0 m => ⟨(key M m0 (m.trans hRLeIterTwo)).2.trans (Subgroup.closure_mono
    fun γ ⟨h, Q, Q', u, v, w⟩ => ⟨h, w ▸ matrix_pair_bound_mul u (matrix_pair_bound_inv v) hProductLeX⟩), fun γ h => ?_⟩⟩
  · obtain ⟨P, u⟩ := hScaled y m
    obtain ⟨γ, h, w⟩ := (key 3 three_pos ((le_trans (by decide) s.1).trans hRLeIterTwo)).1 P y (u.self_of_nhdsWithin m)
    exact ⟨_, inv_mem h, _, integral_matrix_bound_mono w hPowLeX, integral_basis_change_mono (red_act (hCongruenceMem (inv_mem h)) (u.self_of_nhdsWithin m))
      (one_div_le_one_div_of_le r2 (Nat.cast_le.2 hIterTwoLeIter))⟩
  · obtain ⟨δ, d, w⟩ := (key M m0 (m.trans hRLeIterTwo)).1 _ _ (red_act (hCongruenceMem (inv_mem h)) hRescaled)
    exact ⟨_, integral_matrix_bound_mono (matrix_pair_bound_inv w) hPowLeX, inv_mem (mul_mem (inv_mem (Subgroup.subset_closure ⟨hCongruenceMem d, fun _ _ => one_dvd _⟩))
      (mul_mem (inv_mem h) (one_mem _))), by simpa using d⟩

end PureShimuraBounds2.ValuationMatrixBounds.LocalCoordinateBounds
