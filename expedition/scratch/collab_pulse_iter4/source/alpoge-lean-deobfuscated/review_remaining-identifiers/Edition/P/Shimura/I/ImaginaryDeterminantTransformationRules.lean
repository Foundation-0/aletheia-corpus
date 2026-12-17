/- Reading edition
Shows that the imaginary-part determinant transforms under level-fixing symplectic
elements by the squared norm of the automorphy factor. It also bounds functions by
theta-type quantities from weighted square estimates.
-/

import P.Shimura.S.SymplecticPeriodEvaluationMaps
import P.MixedShimura.T.ThetaCoordinateTransport

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FinalAssembly
open Matrix Complex PureShimura2
open Siegel2 (MatrixFamily CoordinateFamily SubFamily intToRat periodGraphQuotient periodGraphInclusion IsInfinitesimallySymplectic act2 den)
open MixedShimura2 (siegelBlockMatrices hSignSq tau2 low toSubmodule2 idempotent_combination_mul MumfordTateAlgebraStatement)
open MixedShimura2.ProjectiveTransfer
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (Siegel2.LayeredIndex g M))}

theorem imag_det_action_factor (H : FiniteCoords) {γ : SubFamily (g + r)} (a : MixedShimura2.FixesLowVectors γ) {T : CoordinateFamily (g + r)} (t : T ∈ siegelBlockMatrices g r) :
    detImTau T = ‖(den γ.1 T).det‖ ^ 2 * detImTau (act2 γ.1 T) := by
  refine imag_det_transform t.1 (H.arithmetic_action_mem a t).1 (by ext; simp) ?_ (fun j => funext fun k => ?_) (int_mul_inclusion_eq_action (H.det_den_ne_zero a t))
  · have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
    rw [map_mul, map_mul] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_J] at this
    exact this
  · have := congrArg (Int.cast : ℤ → ℂ) (congrFun (a j) k)
    simpa [low, Pi.single_apply, apply_ite (Int.cast : ℤ → ℂ)] using this
theorem norm_bound_of_weighted_square_bound (H : FiniteCoords) (G : MixedShimura2.Good g M c 𝒯) {f : CoordinateFamily (g + r) → ℂ} {m : MixedShimura2.ReducedFourVertexData r ℚ} {e : ℕ} {K : ℝ} (K0 : 0 ≤ K)
    (h : ∀ T ∈ siegelBlockMatrices g r, ‖f T‖ ^ 2 * detImTau T ^ e ≤ K * ‖traceCharacter m (hSignSq T)‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ siegelBlockMatrices g r, ‖f T‖ ≤ C * ‖Siegel2.thetaConstantAtLevel M (tau2 T)‖ ^ (2 * e) * ‖traceCharacter m (hSignSq T)‖ := by
  have c0 := G.red.1
  refine growth_bound_of_reduced_bound H G (C := √(K / ((c ^ 2) ^ g) ^ e)) (Real.sqrt_nonneg _) fun γ a T t => ?_
  have x := h _ (H.arithmetic_action_mem a t.1)
  rw [norm_tailWitt, H.im_fiber_arithmetic_action a t.1, ← norm_tailWitt] at x
  have y : ((c ^ 2) ^ g) ^ e ≤ detImTau T ^ e := pow_le_pow_left₀ (by positivity) (pow_sq_le_det_im c0 t.2.1) e
  rw [imag_det_action_factor H a t.1, mul_pow, ← pow_mul ‖_‖] at y
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖f (act2 γ.1 T)‖ ^ 2 * (‖(den γ.1 T).det‖ ^ (2 * e) * detImTau (act2 γ.1 T) ^ e) := mul_le_mul_of_nonneg_left y (by positivity)
    _ = ‖(den γ.1 T).det‖ ^ (2 * e) * (‖f (act2 γ.1 T)‖ ^ 2 * detImTau (act2 γ.1 T) ^ e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left x (by positivity)

theorem pre_finiteness_statement_holds (H : FiniteCoords) (hPullCompat : MumfordTateAlgebraStatement) (st : Siegel2.ModularAndThetaFormPowerComparison) (b1 : MixedShimura2.hBOne) (hb : MixedShimura2.isBoundedMeasurable2) (hSpecial3 : MixedShimura2.ClosedZeroLocusOfGrowthBound) (fiberPoint : ScalarExtendedLieEmbedding) (tr : AutomorphismOrbitCompatibility) (fr : AnalyticFrameCoordinates) : PointMorphisms := by
  rintro n g r 𝔲 D ρ T₀ μ₀ P h₀ M c 𝒯 Γ G im F ⟨k, s, f, hf, hF⟩
  have hBasis := hb g r M c 𝒯 G
  obtain ⟨-, B, t, hBInj, -, hB⟩ := fr n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨t1, t2, -⟩ := tr n g r 𝔲 D ρ T₀ μ₀ P h₀
  have law : ∀ T μ p (a : SquareMatrix n ℂ) T', IsSiegelLift ρ T μ → IsSymplecticIntertwiner ρ ℂ p a → IsSiegelLift ρ T' (a *ᵥ μ) → ∃ (d : CoordinateFamily (g + r)) (z : ℂ),
      p * periodGraphInclusion T = periodGraphInclusion T' * d ∧ (d = 1 → z = 1) ∧ z ^ 2 = d.det ^ (2 * (g + r + 1)) ∧
        ∀ χ ∈ s, f χ (aᵀ * Matrix.of (B T')) = z ^ k * f χ (B T) := fun T μ p a T' h A h' => by
    obtain ⟨d, y, d1, d2, d3, hCombinedWidth, hDetSq⟩ := (hB T μ h).2.2 p a T' A h'
    have hDetNeZero : y.det ≠ 0 := fun o => pow_ne_zero _ d2 (by rw [← hCombinedWidth, o, zero_pow two_ne_zero])
    refine ⟨d, y.det, d1, fun o => by rw [d3 o, det_one], hCombinedWidth, fun χ m => ?_⟩
    have := (hf χ m).1.wt μ _ (hB T μ h).1 y⁻¹ (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hDetNeZero)
    rw [← hDetSq, mul_nonsing_inv_cancel_right _ _ (Ne.isUnit hDetNeZero), det_nonsing_inv, Ring.inverse_eq_inv'] at this
    rw [← this, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hDetNeZero, one_pow, mul_one]
  have hModular : ∀ χ ∈ s, ∃ m, IsBoundedFourierJacobiFunction M (2 * ((g + r + 1) * k)) m fun T => f χ (B T) := fun χ x => by
    obtain ⟨m, e⟩ := P.exists_trace_character_inverse fiberPoint H.m1 χ
    have hTranslate : ∀ T ∈ siegelBlockMatrices g r, ∀ S : CoordinateFamily r, S.IsSymm → f χ (B (T + idempotent_combination_mul g S)) = traceCharacter m S * f χ (B T) := fun T u S y => by
      obtain ⟨μ, h⟩ := P.exists_period_lift hPullCompat u
      obtain ⟨v, v2, q⟩ := P.truncatedExp fiberPoint y
      obtain ⟨A, w⟩ := P.symmetric_corner_translation fiberPoint H.m1 H.base_ad_cube_mul_vec H.hPullData y q
      obtain ⟨d, z, d1, d2, -, d3⟩ := law T μ _ _ _ h A (w T μ h)
      have := ((hf χ x).1.index v v2 _ _ (hB _ _ (w T μ h)).1).symm.trans (d3 χ x)
      rw [d2 (by rw [cocycle_eq_blocks d1, blocks_corner_eq_fromBlocks, ← fromBlocks_one, fromBlocks_add]; simp), one_pow, one_mul] at this
      rw [← this, ← mul_assoc, traceCharacter, e S v y q, one_mul]
    obtain ⟨C, hC⟩ := (hf χ x).1.bdd μ₀ _ (hB _ _ h₀).1
    have q0 : 0 ≤ detImTau T₀ := h₀.1.2.2.det_pos.le
    refine ⟨m, (hf χ x).1.holo.differentiableOn.comp hBInj.differentiableOn fun T u => (P.exists_period_lift hPullCompat u).imp fun μ h => (hB _ μ h).1,
      hTranslate, norm_bound_of_weighted_square_bound H G (K := C ^ 2 * detImTau T₀ ^ ((g + r + 1) * k) * ‖traceCharacter m (-hSignSq T₀)‖ ^ 2) (by positivity) fun T u => ?_⟩
    have y : (hSignSq T₀ - hSignSq T).IsSymm := ((H.base_ad_cube_mul_vec g r).1 _ h₀.1).2.1.sub ((H.base_ad_cube_mul_vec g r).1 _ u).2.1
    obtain ⟨u1, hDecompU, hBoundU, -⟩ := H.symmetric_corner_translation u y
    obtain ⟨μ, h⟩ := P.exists_period_lift hPullCompat u1
    obtain ⟨p, a, A, w⟩ := t2 _ μ h (by rw [hBoundU, add_sub_cancel])
    have A' := A.map ofRealHom
    obtain ⟨d, z, d1, -, d2, d3⟩ := law _ μ _ _ T₀ h A' (w.symm ▸ h₀)
    have hSymplectic := imag_det_transform u1.1 h₀.1.1 (by ext; simp) (SymplecticGroup.mem_iff'.1 A'.1) A'.2.1 d1
    rw [detImTau, hDecompU, ← detImTau] at hSymplectic
    have b := pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (d3 χ x)).symm.trans_le (hC a (t1 p a A))) 2
    have i : f χ (B T) = traceCharacter m (-hSignSq T₀) * traceCharacter m (hSignSq T) * f χ (B (T + idempotent_combination_mul g (hSignSq T₀ - hSignSq T))) := by
      rw [hTranslate T u _ y, ← mul_assoc, ← tailWitt_add_right, ← tailWitt_add_right, show -hSignSq T₀ + hSignSq T + (hSignSq T₀ - hSignSq T) = 0 by abel, tailWitt_zero_right, one_mul]
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k, pow_mul, ← norm_pow, d2, norm_pow, ← pow_mul, mul_assoc 2] at b
    rw [i, hSymplectic, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, ← pow_mul ‖d.det‖]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right b (show 0 ≤ detImTau T₀ ^ ((g + r + 1) * k) * ‖traceCharacter m (-hSignSq T₀)‖ ^ 2 *
      ‖traceCharacter m (hSignSq T)‖ ^ 2 by positivity)).trans_eq ?_) <;> ring
  obtain ⟨e, e0, hEstimate⟩ := wt H st G.grading_rep (θ := MixedShimura2.co (g := g) (r := r) M) fun T u x => coord_none_eq_thetaNull b1 u x
  have w := pow_mem_jacobiSpan respectsWeights_univ (d := 0) (Submodule.sum_mem (uniformAuxiliaryCoordinateData g M _ Set.univ) fun χ x =>
    (hModular χ x).elim fun m h => h.scheme_bound_of_auxiliary_inputs trivial) (2 * e)
  have := zero_set_closed_of_homogeneous b1 hSpecial3 G hBasis w fun T u T' u' z hz => by
    obtain ⟨δ, x, rfl⟩ := hBasis.sep T u T' u' ⟨z, fun o => ((hBasis.off T' u').2 none).elim fun c q => q (by simp [hz, o]), hz⟩
    obtain ⟨a, b⟩ := (hBasis.mem δ).1 x
    obtain ⟨γ, m, A⟩ := im.2 δ x
    obtain ⟨μ, h⟩ := P.exists_period_lift hPullCompat u
    obtain ⟨A', h'⟩ := h.act2 H.routing_lower_bound H.hPullData A
    obtain ⟨d, y, d1, -, d2, d3⟩ := law T μ _ _ _ h A' h'
    obtain rfl : d = den δ.1 T := cocycle_eq_blocks d1
    simp only [Pi.pow_apply, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun χ q => ((hf χ q).1.inv γ m _ _ (hB _ _ h').1).symm.trans (d3 χ q), ← Finset.mul_sum, mul_pow,
      pow_mul z, hEstimate δ a b T u z hz, ← pow_mul y, show k * (2 * e) = 2 * (k * e) by ring, pow_mul y, d2, ← pow_mul, ← pow_mul]
    congr 2; ring
  refine (congrArg (MixedShimura2.Closed2 _ _) (Set.ext fun T => ?_)).mpr this
  simp only [Set.mem_setOf_eq, Pi.pow_apply, Finset.sum_apply, pow_eq_zero_iff (mul_ne_zero two_ne_zero e0.ne')]
  exact ⟨fun ⟨μ, h, z⟩ => ⟨h.1, (hF μ _ (hB T μ h).1).1 z⟩, fun ⟨u, z⟩ =>
    (P.exists_period_lift hPullCompat u).imp fun μ h => ⟨h, (hF μ _ (hB T μ h).1).2 z⟩⟩

end MixedShimura3.FinalAssembly
