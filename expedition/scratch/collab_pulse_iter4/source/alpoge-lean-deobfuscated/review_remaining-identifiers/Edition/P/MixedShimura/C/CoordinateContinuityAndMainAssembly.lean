/- Reading edition
Proves continuity of the entrywise coordinate map on Siegel matrices and combines numerous
analytic and arithmetic inputs into the main bound statement.
-/

import P.MixedShimura.P.PairedMonodromyActions
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)
open Siegel2.IsKeyConsistent
open MixedShimura2.Special2.MainReduction3 (imaginaryCornerShift ArcReductionData ExistsBoundedCommonLieAlgebra)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem continuous_coordinates {G : ℕ} : Continuous (upperTriangularCoords : CoordinateFamily G → Point3 G) := continuous_pi fun p => continuous_id.matrix_elem p.1.1 p.1.2

set_option maxHeartbeats 1000000 in
theorem main_bound_of_inputs2 (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) (hDiffInput2 : SiegelProductProjections) (hUniform12 : AnalyticUniformization.AdjointRepresentationExists) (ht : TensorSquareRepresentation)
    (hPowEq19 : AnalyticUniformization.LatticeSpanProperty) (mon : AnalyticUniformization.CanonicalHeightBoundForInducedHom) (hRigidity : AnalyticUniformization.RationalLieSubalgebraExists) (gram_bound_holds : heightComparison3) (ch : BoundedFrobeniusPrime) (periodStatement : periodicCurveStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance)
    (hRegular18 : ProductCompatibilityStatement) (line_period_statement_holds : LinePeriodStatement) (hReduction12 : AlgebraicMonodromyLieStatement) (hNormSmul : ExistsBoundedCommonLieAlgebra) : MonodromyNormalizationStatement := by
  intro g r c₀ d _
  obtain ⟨c₁, line_period_statement_holds⟩ := line_period_statement_holds
  obtain ⟨c₂, g2⟩ := exists_power_bound_after_shift l1 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hPullData g r
  obtain ⟨c₃, hC3Spec⟩ := exists_power_bound_after_shift l1 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hPullData (g + g) (r + r)
  obtain ⟨c₄, hNormSmul⟩ := hNormSmul (g + g) (r + r) c₀
  obtain ⟨C, hC, hCSpec⟩ := exists_conj_size_bound_of_equivalent routing_lower_bound gram_bound_holds (g + r)
  obtain ⟨c, hc⟩ := exists_exponent_dominating_polynomial c₀ c₁ (c₂ + c₃ + 1) c₄ C
  refine ⟨c, fun X e _ h S Γ ρ hX hz hzBound => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, hProjectionSpec⟩ := exists_paired_monodromy hzBound routing_lower_bound overflow_le_bucket_capacity hSum8 hStep53 hAnalyticInput9 hDiffInput2 hUniform12 ht hPowEq19 mon hRigidity rho_inv_mul_rho base_ad_cube_mul_vec hRegular18 hReduction12
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, hLamEq⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have hOnS := fun p (hp : p ∈ S) => shifted_mem_of_norm_bound hzBound base_ad_cube_mul_vec hRegular18 hp hW
  obtain ⟨s, y, n, β, remaining_condition, T, A, b, o, σ, a, k, P0, hRay, hSampleSpec, hValid, hc0, hR, hBetaCompat, hSAux, hwAux, hgen, hk, hch, hE⟩ :=
    line_period_statement_holds _ _ d e X h S Γ (shiftImaginaryCorner (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' hzBound.size hz hzBound.cast_val_of_dvd hzBound.conn hzBound.bound7
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ siegelProof _ by
        rw [sym_embedVector, hLamEq]; exact up_add_one_mem (hzBound.matrixBlock p hp).1 (upImagPosSemidef_of_mem (hOnS p hp h2).1), fun γ p hp => by
        show _ = upperTriangularCoords (act2 γ.1.1 (sym (shiftImaginaryCorner (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [sym_embedVector, up, (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec (fixesLowVectors_of_product hzBound hRegular18 γ) (hzBound.matrixBlock p hp).1).2.2 _ (isSymm_smul_one _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← hLamEq] at hOnS hY
  have hLamNonneg : 0 ≤ lam := by rw [hLamEq]; positivity
  clear hLamEq
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hYPowNonneg : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have hTwoLeExp : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have hAbsLamAddOneLeExp : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have hOneLeK : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have hKNonneg : 0 ≤ K := by linarith
  have hOneLeKSquare : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le hOneLeK hOneLeK
  have hOneLeKFourth : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le hOneLeKSquare hOneLeKSquare
  have hExpWLeK : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (exp_le_two_pow_of_two_mul_le (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → Point3 (augmentedCoordinates g r) → Point3 (g + r) := fun j v => restrictSymmetricCoordinates (finiteIndex j) (shiftImaginaryCorner (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (principalSymmetricBlock j v) := fun j v => by
    simp only [F]; rw [sym_restrictCoords, sym_embedVector, up_submatrix_finiteIndex]; rfl
  have cF : ∀ j v, F j v = upperTriangularCoords (up (lam + 1) (principalSymmetricBlock j v)) := fun j v => by rw [← sF, ((hSum8 _).2.1 _).1]
  have hFAnalytic : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (analyticAt_restrictCoords _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (principalSymmetricBlock j p.2.1) ∈ siegelProof (g + r) := fun p hp h2 j =>
    up_add_one_mem (principal_block_mem_domain hzBound hRegular18 hp j) (upImagPosSemidef_of_mem ((hOnS p hp h2).2 j))
  have hUpEquivariant : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (principalSymmetricBlock j (act5 γ.1 p.2.1)) = act2 (ρ j γ).1 (up (lam + 1) (principalSymmetricBlock j p.2.1)) :=
    fun p hp γ j => by
      rw [component_action_eq_rho_action hzBound hAnalyticInput9 hRegular18 γ hp, up, up, (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec ((hzBound.grp γ).2.2 j) (principal_block_mem_domain hzBound hRegular18 hp j)).2.2 _ (isSymm_smul_one _)]
  have hBetaMemS : ∀ i, ∀ u ∈ upperHalf, (upperRay s y u, β i u) ∈ S := fun i => (P0.monoElt i).2
  have hM := fun i j => periodStatement (g + r) (remaining_condition i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (hFAnalytic j _).comp (analyticOnNhd_fst (P0.monoElt i).1 u hu))
    (fun u hu => show sym _ ∈ siegelProof _ by rw [sF]; exact mF _ (hBetaMemS i u hu) (hRay u hu) j) (P0.remaining_condition i).1 (isNearInteger_rho hzBound j _)
    fun u hu => by
      rw [(P0.remaining_condition i).2.2 u hu, act5, sF, cF]
      exact congrArg upperTriangularCoords (hUpEquivariant _ (hBetaMemS i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := hSAux 0 (mem_ball_self hValid.1)
  have r₀ := hwAux 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα hLinApprox2 using (hzBound.admissible_of_index W (by linarith) _ h₀ r₀).2
  replace hLinApprox2 : ∀ j, Control (Real.exp V₀) (inducedMap (act2 (α j).1 (principalSymmetricBlock j (σ 0).1))) := fun j =>
    bound_mono8 (hLinApprox2 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, principalSymmetricBlock j (σ 0).1 ∈ siegelBlockMatrices g r := principal_block_mem_domain hzBound hRegular18 h₀
  have s₀ : ∀ j, up (lam + 1) (principalSymmetricBlock j (σ 0).1) ∈ siegelProof (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) hTwoLeExp hAbsLamAddOneLeExp ((hOnS _ h₀ n₀).2 j) (hLinApprox2 j)
  have hEqvSigma : ∀ i j (κ : SubFamily (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (principalSymmetricBlock j (σ 0).1))
      (act2 κ.1 (up (lam + 1) (principalSymmetricBlock i (σ 0).1))) → Control (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    bound_mono8 (hCSpec _ (s₀ i) _ (s₀ j) _ _ κ _ _ hOneLeKFourth (f₀ i) (f₀ j) a) fin
  have hUpBetaMem : ∀ i j, up (lam + 1) (principalSymmetricBlock j (β i I).1) ∈ siegelProof (g + r) := fun i => mF _ (hBetaMemS i I I_mem_region) (hRay I I_mem_region)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (principalSymmetricBlock j (σ 0).1)) (up (lam + 1) (principalSymmetricBlock j (β i I).1)) := fun i j => by
    have := hE i _ (restrictSymmetricCoordinates (finiteIndex j)) (fun v _ => analyticAt_restrictCoords _ v) (mapsTo_restrictCoords_upper (finite_index_injective2 j))
    rw [hBetaCompat] at this
    refine eqv_mono ?_ (s₀ j) (hUpBetaMem i j) hExpWLeK
    rw [← sF, ← sF]; exact this
  have hSquareAddFourLeK : ∀ i, (remaining_condition i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (pow_two_mul_three_and_sq_le_exp 0 (remaining_condition i) _ (by push_cast; linarith) (by linarith [(P0.remaining_condition i).2.1])).2
  have e2 : ∀ i j b, isCuspLimit (fun u => principalSymmetricBlock j (β i u).1) b → up (lam + 1) b ∈ siegelProof (g + r) ∧
      Eqv (K * K) (up (lam + 1) (principalSymmetricBlock j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := shifted_limit_mem_and_tendsto lam hb fun u hu => (hOnS _ (hBetaMemS i u hu) (hRay u hu)).2 j
    have := (hM i j).2.2.2.2.2 (upperTriangularCoords (up (lam + 1) b)) ⟨show sym _ ∈ siegelProof _ by rwa [sym_of_isSymm a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, sym_of_isSymm a1.1] at this
    exact ⟨a1, eqv_trans (e1 i j) (eqv_mono this (hUpBetaMem i j) a1
      (le_trans (by nlinarith [sq_nonneg ((remaining_condition i : ℝ) - 2)]) (hSquareAddFourLeK i))) hKNonneg hKNonneg⟩
  obtain ⟨δ, hδ, -, hDeltaSpec⟩ := (hRegular18 g r g r).2.1 _ _ (hα false) (hα true)
  have hDeltaActionSym : ∀ p ∈ S, act2 δ.1 (sym p.2.1) = reindexedBlockDiagonal (act2 (α false).1 (principalSymmetricBlock false p.2.1)) (act2 (α true).1 (principalSymmetricBlock true p.2.1)) :=
    fun p hp => by rw [← hDeltaSpec _ (principal_block_mem_domain hzBound hRegular18 hp false) _ (principal_block_mem_domain hzBound hRegular18 hp true), ← (hzBound.matrixBlock p hp).2]
  have sh : ∀ t, imaginaryCornerShift (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [hBetaCompat, imaginaryCornerShift, sym_embedVector, up_add_neg_imaginary_corner]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, hOtherNSpec, hPairSpec, hPeriod, hOtherPeriod⟩ := hNormSmul Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, hAbsLamAddOneLeExp.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (hzBound.matrixBlock p hp).1,
      fun γ => ⟨fixesLowVectors_of_product hzBound hRegular18 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, hzBound.cast_val_of_dvd.exists_stabilize_of_monotone γ.1 γ.2 p hp, sym_action_eq_arithmeticAction hzBound hAnalyticInput9 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := hProjectionSpec p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨hValid, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := hSAux ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (hzBound.admissible_of_index _ (by linarith) _ hξ (hwAux m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hδ (hzBound.matrixBlock _ h₀).1).1
      have a2 := hC3Spec _ (hzBound.matrixBlock _ h₀).1 lam _ δ hδ hTwoLeExp hAbsLamAddOneLeExp (hOnS _ h₀ n₀).1 (by
        rw [hDeltaActionSym _ h₀] at a1 ⊢
        rw [((hRegular18 g r g r).1 _ _).2.2 a1]
        exact isLinearApproach_pairMatrix (Real.exp_pos _).le (hLinApprox2 false) (hLinApprox2 true))
      show Control _ (hcLe2 (sym (act5 δ (a.β 0))))
      rw [sym_action_eq hSum8 δ _ (hValid.2.2 (by rw [hc0]; exact mem_ball_self hValid.1)), hBetaCompat, sym_embedVector]
      refine bound_mono8 a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, remaining_condition, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.monoElt, P0.all, P0.existsUnique_lift2, P0.remaining_condition,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => hEqvSigma _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, b1, first_index_card_le_two_pow_T⟩ := key
      refine ⟨imaginaryCornerShift (lam + 1) b, add_corner_mem_mixed (mem_mixed_of_mem_siegel b1) (isSymm_smul_one _), ?_⟩
      refine (((continuous_sym2.add continuous_const).tendsto b).comp first_index_card_le_two_pow_T).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, up_add_neg_imaginary_corner]
    · have hu : (t : ℂ) * I ∈ upperHalf := by simpa [upperHalf] using ht
      show Control _ (hcLe2 (sym (act5 γ (F j (β i (t * I)).1))))
      rw [sym_action_eq hSum8 γ _ (show sym _ ∈  siegelProof _ by rw [sF]; exact mF _ (hBetaMemS i _ hu) (hRay _ hu) j), sF]
      exact g2 _ (principal_block_mem_domain hzBound hRegular18 (hBetaMemS i _ hu) j) lam _ γ hγ (le_max_of_le_right hTwoLeExp) (le_max_of_le_right hAbsLamAddOneLeExp)
        ((hOnS _ (hBetaMemS i _ hu) (hRay _ hu)).2 j) (bound_mono8 a1 (le_max_left _ _))
  · have hSymRestrict : ∀ v : Point3 (augmentedCoordinates g r), sym (restrictSymmetricCoordinates (finiteIndex j ∘ Fin.castAdd r) v) = tau2 (principalSymmetricBlock j v) := fun v => sym_restrictCoords _ v
    obtain ⟨b, b1, first_index_card_le_two_pow_T⟩ := (periodStatement g (remaining_condition i) (fun u => restrictSymmetricCoordinates (finiteIndex j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (analyticAt_restrictCoords _ _).comp (analyticOnNhd_fst (P0.monoElt i).1 u hu))
      (fun u hu => show sym _ ∈ siegelProof _ by rw [hSymRestrict]; exact (principal_block_mem_domain hzBound hRegular18 (hBetaMemS i u hu) j).2) (P0.remaining_condition i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg tau2 (component_action_eq_rho_action hzBound hAnalyticInput9 hRegular18 (T i) (hBetaMemS i u hu) j)
        rw [(action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec ((hzBound.grp _).2.2 j) (principal_block_mem_domain hzBound hRegular18 (hBetaMemS i u hu) j)).2.1, h1] at a1
        rw [(P0.remaining_condition i).2.2 u hu, act5, hSymRestrict]
        exact congrArg upperTriangularCoords a1).2.2.1 rfl
    exact ⟨sym b, b1, ((continuous_sym2.tendsto b).comp first_index_card_le_two_pow_T).congr fun t => hSymRestrict _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (principalSymmetricBlock j (σ 0).1)) (act2 (ρ j γ).1 (up (lam + 1) (principalSymmetricBlock j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨hChLeft, hChRight⟩ := ((ch _ k a hValid).1 _ (hch γ hγ)).2.2 _ (restrictSymmetricCoordinates (finiteIndex j)) (fun v _ => analyticAt_restrictCoords _ v)
          (mapsTo_restrictCoords_upper (finite_index_injective2 j))
        have a2 : Eqv (2 ^ k) (sym (restrictSymmetricCoordinates (finiteIndex j) (a.β a.c))) (sym (restrictSymmetricCoordinates (finiteIndex j) (act5 γ.1 (a.β a.c)))) :=
          ((ch _ k _ hChLeft).1 _ hChRight).2.1
        rw [sym_restrictCoords, sym_restrictCoords, sym_action_eq hSum8 _ _ (hValid.2.2 (mem_ball_self hValid.1)), hc0, hBetaCompat, sym_embedVector, up_submatrix_finiteIndex] at a2
        have a3 : act2 γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (act5 γ.1 (σ 0).1)) := by
          rw [sym_action_eq_arithmeticAction hzBound hAnalyticInput9 γ h₀]
          exact (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec (fixesLowVectors_of_product hzBound hRegular18 γ) (hzBound.matrixBlock _ h₀).1).2.2 _ (isSymm_smul_one _)
        rw [a3, up_submatrix_finiteIndex] at a2
        have hMulLeftLe := (pow_two_mul_three_and_sq_le_exp k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have hDistLe34 : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine eqv_mono (κ := 2 ^ k) ?_ (s₀ j) (arithmeticAction_mem_and_inv_cancel routing_lower_bound _ (s₀ j)).1 (by nlinarith)
        rw [← hUpEquivariant _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact eqv_trans (eqv_trans (e1 i j) (eqv_mono a2 (hUpBetaMem i j) (arithmeticAction_mem_and_inv_cancel routing_lower_bound _ (hUpBetaMem i j)).1 (hSquareAddFourLeK i)) hKNonneg hKNonneg)
          (eqv_arithmeticAction2 gram_bound_holds (eqv_mono (eqv_symm (e1 i j)) (hUpBetaMem i j) (s₀ j) (by nlinarith)) (hUpBetaMem i j) (s₀ j) hOneLeKSquare _)
          (by linarith) (by linarith)
    refine ⟨hEqvSigma j j _ a1, hEqvSigma j j _ (eqv_symm ?_)⟩
    have a2 := eqv_arithmeticAction2 gram_bound_holds a1 (s₀ j) (arithmeticAction_mem_and_inv_cancel routing_lower_bound _ (s₀ j)).1 hOneLeKFourth (ρ j γ)⁻¹
    rwa [(arithmeticAction_mem_and_inv_cancel routing_lower_bound _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (act2 κ.1 b) = act2 κ.1 (up (lam + 1) b) from
      ((action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hκ h1.1).2.2 _ (isSymm_smul_one _)).symm] at a3
    exact eqv_trans a3 (eqv_arithmeticAction2 gram_bound_holds (eqv_symm a2) a1 (s₀ false) hOneLeKSquare κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := hPairSpec
    simp only [← (hzBound.matrixBlock p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, hMulLeftLe, hDistLe34⟩ =>
      ⟨a3, B, fun i j => (hMulLeftLe i j).trans (Nat.cast_le.2 this), hDistLe34⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast hOtherNSpec.trans (exp_le_two_pow_of_two_mul_le (n := X ^ c) (by push_cast; linarith))
    simp only [← hDeltaActionSym p hp]
    exact le_trans hPeriod (Submodule.span_mono fun _ ⟨a3, B, hMulLeftLe, hDistLe34⟩ =>
      ⟨a3, B, fun i j => (hMulLeftLe i j).trans (Nat.cast_le.2 this), hDistLe34⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (hzBound.matrixBlock p hp).2, ← (hzBound.matrixBlock q hq).2]
    exact hOtherPeriod _ ⟨q, hq, rfl⟩

end MixedShimura2.Special2
