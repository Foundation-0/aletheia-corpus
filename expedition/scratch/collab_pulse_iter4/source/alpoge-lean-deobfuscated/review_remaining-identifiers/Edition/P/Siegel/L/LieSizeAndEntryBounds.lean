/- Reading edition
Proves exponent bounds for Lie algebra sizes, bounds Hodge matrix entries by field degree
and height data, converts logarithmic bounds into power bounds, and lifts congruences to
±1 modulo 4.
-/

import P.Siegel.E.EffectiveTransferStatements
import P.AdditionalResults.E.ExplicitTracePairingExponentBounds
import P.Siegel.E.ExplicitReducedHodgeMetricBounds
import P.Siegel.T.ThetaLevelCongruences

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem lie_size_exponent_bound (overflow_le_bucket_capacity : SpecialLieStructure) (hFrame23 : GrowthBounds.ExplicitProjectionEntryBound) : LieSizeExponentBound := by
  intro g c c0 R₀ hR hκ hcR
  obtain ⟨C, A, b1, hA, hFrame23⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ GrowthBounds.E 12 R₀ ∧ C ≤ A ∧ GrowthBounds.projectionEntryBound g c C :=
    ⟨_, _, le_rfl, le_rfl, hFrame23 g c R₀ hR hκ c0 hcR⟩
  obtain ⟨a, b2, hA2⟩ := ThetaMatrixArithmetic.Z.effective_trace_orthogonal_bounds (SymplecticIndex g) _ (hR.E 1) (GrowthBounds.hMeetEstimate hR hκ)
  rw [GrowthBounds.E_comp] at b2
  refine ⟨A + 2 + a, GrowthBounds.le_E_succ_of_Le (k := 12) hR (by have := GrowthBounds.up (k := 12) b2; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X hX hs => ?_⟩⟩
  · obtain ⟨v, hv, hvSpec⟩ := hFrame23 𝔩 τ N hr h hd
    have hPos13 : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • ThetaMatrixArithmetic.flattenedMulVecMap (ThetaMatrixArithmetic.queryKey v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [ThetaMatrixArithmetic.flattenedMulVecMap, ThetaMatrixArithmetic.flattenMatrix, ThetaMatrixArithmetic.queryKey, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, hPos13,
        -Fintype.sum_sum_type]
    refine ThetaMatrixArithmetic.small_of_bounded_integral_projection (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [ThetaMatrixArithmetic.hScalePow]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← ThetaMatrixArithmetic.intMatrixToRat_single_one, ← ThetaMatrixArithmetic.intMatrixToRat_matrix_action]
      exact (hvSpec _).1
    · obtain ⟨e, z, e0, hz⟩ := ThetaMatrixArithmetic.exists_integral_matrix_multiple x
      have : (N : ℚ) • ThetaMatrixArithmetic.queryKey z = ThetaMatrixArithmetic.queryKey (ThetaMatrixArithmetic.flattenedMulVecMap v z) := sub_eq_zero.1 (trace_form_nondegenerate overflow_le_bucket_capacity h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (hvSpec z).1) (hvSpec z).2)
      rw [ThetaMatrixArithmetic.intMatrixToRat_matrix_action, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ hPos13]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (hv _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (ThetaMatrixArithmetic.nat_le_pow_of_two_le p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (hA2 𝔩.toSubmodule X hX hs).2 (trace_form_nondegenerate overflow_le_bucket_capacity h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem hodge_entry_bound_of_growth (f2 : ThetaMatrixArithmetic.BinaryField) {g M R₀ : ℕ} (G : GrowthBounds.Good g M R₀) : ∃ C : ℝ, C ≤ GrowthBounds.E 3 R₀ ∧ ∀ (τ : CoordinateFamily g) k η,
    IsReduced3 (1 / N.reduce2 g) τ → Support2 M k τ → HasIntegralHeightBound M k τ η → ∀ i j, |hcLe2 τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1) := by
  obtain ⟨hR, hκ⟩ := GrowthBounds.large_base_and_genus_le_of_growth G
  obtain ⟨c, C, δ, hAevalTower, c0, hcR, B, -, C0, δ0, b1, b2, hFirstIndexCard, hCostLeSize, de⟩ := GrowthBounds.exists_bounded_theta_constants G
  rw [← hAevalTower]
  obtain ⟨c', hFirstSizeLe, c1, hcSpec⟩ := explicit_reduced_metric_bounds g c c0 R₀ hR hκ hcR
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c, GrowthBounds.real_le_E_succ_of_abs_le (k := 2) hR (by
    have := GrowthBounds.real_le_E_of_le_base 2 b1; have := GrowthBounds.real_le_E_of_le_base 2 b2; have := GrowthBounds.real_le_E_of_le_base 2 hFirstIndexCard; have := GrowthBounds.real_le_E_of_le_base 2 hCostLeSize
    have := GrowthBounds.real_le_E_of_le_base 2 hcR; have := GrowthBounds.le_E_of_le 2 hκ; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound),
    fun τ k η hr hk ⟨hTau, s, s0, hs⟩ i j => ?_⟩
  clear b1 b2 hFirstIndexCard hCostLeSize hFirstSizeLe hcR hκ hR hAevalTower G
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, ten_pow_eight_le_T⟩ := B.ratIndicator τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖thetaConstantAtLevel M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 ten_pow_eight_le_T i hi)) hTau (hs i).2.1 (hs i).2.2
    have b : ‖s * thetaConstantAtLevel M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖thetaConstantAtLevel M τ l‖ * (‖s‖ * ‖thetaConstantAtLevel M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖thetaConstantAtLevel M τ i‖ * (‖s‖ * ‖thetaConstantAtLevel M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have hcLe := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |empty2 (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg hcLe) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum hcLe (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((hcSpec τ hr).2 i j)
  have h5 := abs_sub (hcLe2 τ i j + empty2 (τ.map im) i j) (empty2 (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

theorem reduced_entry_bound (f2 : ThetaMatrixArithmetic.BinaryField) : GrowthBounds.ReducedEntryBoundFromIntegralSize := fun _ _ _ G τ k η h1 h2 h3 i j =>
  let ⟨_, b, H⟩ := hodge_entry_bound_of_growth f2 G
  (H τ k η h1 h2 h3 i j).trans (mul_le_mul_of_nonneg_right (GrowthBounds.real_le_E_of_le_E b) (by have := h3.1; positivity))

theorem le_pow_of_le_log_pow (a d N : ℕ) (h : (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a) :
    N ≤ (d + 2) ^ ((2 + (2 * (a + 1) + 1) * (a + 1)) * 2) := by
  obtain rfl | hPos13 := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hPos13
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, hOneLeY, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have hLogNonneg := Real.log_nonneg hOneLeY
  have l1 := Real.log_le_self (zero_le_one.trans hOneLeY)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := ThetaMatrixArithmetic.nat_le_pow_of_two_le p2 (2 * (a + 1))
  have hOneLeCoef : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at hOneLeCoef
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans hOneLeCoef)), one_le_mul_of_one_le_of_one_le hOneLeCoef hOneLeY]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans hOneLeCoef) hLogNonneg)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (pow_le_pow_mul6 (by positivity) h2 2))

open ThetaMatrixArithmetic in
theorem exists_lift_congr_pm_one (hMulLeftLe : GaloisCompositionAndLevelFourAction) (d : ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) {g M : ℕ} {c' : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hM : 0 < M) (hPullData : 4 ∣ M)
    (B : Base g M c' 𝒯) (a1 : NormalizedThetaGaloisAtLevel g M) (τ : CoordinateFamily g) (k : ComplexSubfield) (σ : ℂ ≃+* ℂ) (hk : Support2 M k τ) (hσ : Invariant2 k σ) :
    ∃ u, GaloisCompatibleData σ τ τ u ∧ (Siegel2.CongruentMod 4 (u 4) 1 ∨ Siegel2.CongruentMod 4 (u 4) (-1)) := by
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast isPrimitiveRoot_ex_inv (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_mem_subfield hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_int_div] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : Siegel2.CongruentMod (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, hKappaNe, h⟩ := mk.val
  replace h : ∀ c, σ (thetaConstantAtLevel M τ c) = κ * thetaConstantAtLevel M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [shift_survives_zero_eq_self] at p
    rw [theta_level_eq_shifted d hk.1, theta_level_eq_shifted d mk.tgt, ← theta_rational_eq_shifted d hk.1, h M _ (by positivity) dvd_rfl, theta_rational_eq_shifted d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := matrix_congr_iff_exists_smul.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, reduce2, reduce2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, ten_pow_eight_le_T⟩ := B.ratIndicator τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 ten_pow_eight_le_T c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * thetaConstantAtLevel M τ c₀ / σ (thetaConstantAtLevel M τ c₀), div_ne_zero (mul_ne_zero hKappaNe n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [valueRatio, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have hParity := (B.hLiftCongr γ hγ).imp (matrix_congr_of_dvd (hPullData.mul_left 2)) (matrix_congr_of_dvd (hPullData.mul_left 2))
  have hFourDvd : 4 ∣ 2 * M ^ 2 := (hPullData.pow two_ne_zero).mul_left 2
  have u4 := (congr_iff_reduce_eq.1 (mk.action_entry_compatible 4 _ (by positivity) hFourDvd)).trans (congr_iff_reduce_eq.1 (matrix_congr_of_dvd hFourDvd u1))
  refine ⟨_, (hMulLeftLe g).1 σ _ _ _ _ _ _ mk ((hMulLeftLe g).2 γ τ' mk.tgt hParity), ?_⟩
  simpa only [congr_iff_reduce_eq, map_mul, u4, map_one, mul_one] using hParity

end Siegel2.ThetaAndLieBounds
