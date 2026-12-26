/- Reading edition
Combines analytic uniformization hypotheses, action conditions and growth assumptions to
derive the tangency input statement used later in the main argument.
-/

import P.MixedShimura.P.ProductSiegelImaginaryPartBounds
import P.MixedShimura.B.BlockDiagonalProductEmbeddings
import P.SpecialSubvarieties.D.DerivationDescentStatements
set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Matrix Complex Filter Topology Siegel2 MixedShimura2
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords)
open MvPolynomial (X aeval rename)
open GrowthBounds (ScaleAtLeast65536 E)
open MixedShimura2.Special2 (sym_is_symm2 tau_add_corner add_corner_mem_mixed)
open MixedShimura2.Special2.ResidueBox

theorem tangent_input_proof (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (hAuxInput12 : AnalyticUniformization.ActionCocycleIdentities) (hStep53 : AnalyticUniformization.hJCube) (ci : AnalyticUniformization.InverseFunctionTheorem2) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (b1 : hBOne) (blockSumEmbedding : isBoundedMeasurable2)
    (good : UniformThetaBoundsAndRelations) (polynomial_cut_statement_holds : BoundedThetaChartEquations) : TangentDeformationExists := by
  rintro g M lv r R hTowerInput T₀ hT₀ c₀ hCZero v ⟨y, hY, hYSpec, y2, hYAux⟩
  have hLevelSix : logT 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (GrowthBounds.E_mono_index (by norm_num) _)).trans lv.2⟩
  have hGood := (good g M hLevelSix).good
  have b := blockSumEmbedding g r M _ _ hGood
  have U := UniformizationLift.wittVariables routing_lower_bound hSum8 hStep53 rho_inv_mul_rho base_ad_cube_mul_vec b1 b
  obtain ⟨𝓔, hEquations, E2⟩ := polynomial_cut_statement_holds g M hLevelSix r R hTowerInput (none, c₀ none)
  have one : 1 ≤ E 10 R := GrowthBounds.le_E_of_le 10 ((GrowthBounds.le_E_of_le 95 lv.1).trans hTowerInput.1)
  have two : E 9 R ≤ E 10 R := GrowthBounds.E_mono_index (by norm_num) R
  generalize E 9 R = N' at hEquations two
  generalize E 10 R = N at hYAux one two
  clear lv hLevelSix hTowerInput
  obtain ⟨S, s1, s2⟩ := exists_symm_with_halfQuad (fun o => log (MixedShimura2.co M T₀ (none, c₀ none) / MixedShimura2.co M T₀ (o, c₀ o)) / (2 * Real.pi * I))
    (by rw [div_self (hCZero none), log_one, zero_div])
  obtain ⟨T, eT⟩ : ∃ T, T = T₀ + idempotent_combination_mul g S := ⟨_, rfl⟩
  have hT : T ∈ siegelBlockMatrices g r := eT ▸ add_corner_mem_mixed hT₀ s1
  have hTauEq : tau2 T = tau2 T₀ := eT ▸ tau_add_corner _ _
  have hLocalLiftEq : ∀ o, localLift T o = localLift T₀ o := fun o => congrArg (· *ᵥ flattenMatrix o) (by rw [eT]; ext i j; simp [traceOrthogonalCenter])
  have hCoFactor : ∀ p : PreservesUpper g r M, MixedShimura2.co M T p = y 0 p * MixedShimura2.co M T₀ (none, c₀ none) := fun ⟨o, c⟩ => by
    have a1 : MixedShimura2.co M T (o, c) = MixedShimura2.co M T₀ (o, c) * ex (halfQuadraticForm S o) := by
      rw [eT, ← deform_zero_linear_at_one, (deform_mem_and_coord_eq hT₀ isSymm_zero rfl s1 1).2, co_eq_theta_mul_exp hT₀.1, mul_assoc, ← GaloisActionOnDomainPoints.ex_add]
      simp [localLift, lowerBlockMinor, traceOrthogonalCenter, halfQuadraticForm]
    rw [a1, s2, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (hCZero none) (hCZero o)), hYSpec]
    ring
  have u0 : ∀ o, y 0 (o, c₀ o) = 1 := fun o => by rw [hYSpec]; exact div_self (hCZero o)
  have n1 : ∀ o, MixedShimura2.co M T (o, c₀ o) ≠ 0 := fun o => by rw [hCoFactor, u0, one_mul]; exact hCZero none
  have n0 := n1 none
  have ye : ∀ k, y 0 k = MixedShimura2.co M T k / MixedShimura2.co M T (none, c₀ none) := fun k => by
    rw [hCoFactor, hCoFactor, u0, one_mul, mul_div_cancel_right₀ _ (hCZero none)]
  have hVZeroOfYEq : ∀ p c, y 0 p = valueRatio M (c₀ none) (tau2 T₀) c → v p = 0 := fun p c e =>
    (hasDerivAt_pi.1 y2 p).unique ((hasDerivAt_const _ (valueRatio M (c₀ none) (tau2 T₀) c)).congr_of_eventuallyEq
      ((hYAux (X (.inr p) - X (.inl (some c))) ((bounded_X_sub_X2 _ _).mono one) (by rw [← hYSpec]; simpa [sub_eq_zero] using e)).mono
        fun s h => by simpa [sub_eq_zero] using h))
  have cn : ∀ c, y 0 (none, c) = valueRatio M (c₀ none) (tau2 T₀) c := fun c => by
    rw [hYSpec, valueRatio, ← co_none_eq_theta_constant2 hT₀.1, ← co_none_eq_theta_constant2 hT₀.1]
  rw [← hYSpec] at hYAux
  have hSymEqT : sym (upperTriangularCoords T) = T := IsKeyConsistent.sym_of_isSymm hT.1
  have v0 : upperTriangularCoords T ∈ {v : Point3 (g + r) | sym v ∈ siegelBlockMatrices g r} := show sym _ ∈ siegelBlockMatrices g r by rwa [hSymEqT]
  have xa := analyticAt_pi_iff.1 hY
  have on : UniformizationLift.IsChartPreimage {v : Point3 (g + r) | sym v ∈ siegelBlockMatrices g r} (fun v => MixedShimura2.co M (sym v)) (none, c₀ none) (upperTriangularCoords T) (y 0) :=
    ⟨v0, by simpa only [hSymEqT] using n0, funext fun k => by simp only [F.embed2, hSymEqT, ye]⟩
  obtain ⟨ψ, hFirstThetaCoord, hSecondThetaCoord, hThetaPairCoords⟩ := U.lift ci hAuxInput12 on
  have hPsiYZero : ψ (y 0) = upperTriangularCoords T := on.2.2 ▸ hSecondThetaCoord.self_of_nhds
  have ne : ∀ k, MixedShimura2.co M T k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((ye k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, IsAdapted (admissibleFamilies g M) (y s) := by
    obtain ⟨⟨V, hV, a1⟩, -⟩ := b.off _ hT
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (n1 o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c₀ o, s2 o⟩⟩
  have hAevalEq : ∀ (x : PreservesUpper g r M → ℂ) (f : MvPolynomial (Option (PreservesUpper g r M)) ℤ), aeval (Sum.elim (fun o : Option (LayeredIndex g M) =>
      o.elim (Special2.seq2 M) (valueRatio M (c₀ none) (tau2 T₀))) x) (rename (fun o => o.elim (.inl none) .inr) f) =
      aeval (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) x) f := fun x f => by
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext o; cases o <;> rfl
  have hEventuallyEquationsZero : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) (y s)) f = 0 :=
    𝓔.eventually_all.2 fun f hf => (hYAux _ (Condition.mono (rename6 (hEquations f hf).1 _) two)
      (by rw [hAevalEq, funext ye]; exact (hEquations f hf).2 T hT n0)).mono fun s h => (hAevalEq _ f).symm.trans h
  have hEventuallyOn : ∀ᶠ s in 𝓝 0, UniformizationLift.IsChartPreimage {v : Point3 (g + r) | sym v ∈ siegelBlockMatrices g r} (fun v => MixedShimura2.co M (sym v)) (none, c₀ none)
      (ψ (y s)) (y s) := by
    filter_upwards [off, hEventuallyEquationsZero, hY.continuousAt.eventually hThetaPairCoords] with s s1 s2 hFrame6
    obtain ⟨τ, t1, t2, hTauSpec⟩ := E2 (y s) s2 s1
    have := IsKeyConsistent.sym_of_isSymm t1.1
    exact hFrame6 ⟨upperTriangularCoords τ, show sym _ ∈ siegelBlockMatrices g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.embed2, this] using congrFun hTauSpec k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (hFirstThetaCoord.comp hY).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => upperTriangularCoords T + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (upperTriangularCoords T)
  have sl : ∀ s : ℂ, sym (upperTriangularCoords T + s • w) = T + s • sym w := fun s =>
    ((IsKeyConsistent.symmetrizeMap _).map_add _ _).trans (congrArg₂ (· + ·) hSymEqT ((IsKeyConsistent.symmetrizeMap _).map_smul _ _))
  have hAnalyticCoords := analyticAt_pi_iff.1 (U.hAnalytic2 _ v0)
  have main : ∀ p : PreservesUpper g r M, HasDerivAt
      (fun s : ℂ => MixedShimura2.co M (T + s • sym w) p / MixedShimura2.co M (T + s • sym w) (none, c₀ none)) (v p) 0 := fun p => by
    have a1 := ((hAnalyticCoords p).fun_div (hAnalyticCoords (none, c₀ none)) (by simpa only [hSymEqT] using n0)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw hPsiYZero.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    rw [← (a2.congr_of_eventuallyEq (hEventuallyOn.mono fun s s1 => (congrFun s1.2.2 p).symm)).unique (hasDerivAt_pi.1 y2 p)]
    simp only [Function.comp_def, sl] at a3
    exact a3
  have d0 := (hAnalyticCoords (none, c₀ none)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => MixedShimura2.co M (sym v) (none, c₀ none)) (upperTriangularCoords T) w = D at d0
  have d1 := d0.continuousAt.eventually_ne (y := 0) (by simpa using n0)
  have t0 : tau2 (sym w : CoordinateFamily (g + r)) = 0 := by
    refine hGood.base.theta_tangent_eq_zero_of_proportional (tau2 T) hT.2 _ (D / MixedShimura2.co M T (none, c₀ none)) ((sym_is_symm2 w).submatrix _) fun i => ?_
    have a1 := (main (none, i)).fun_mul d0
    rw [hVZeroOfYEq _ _ (cn i), zero_mul, zero_add, zero_smul, add_zero] at a1
    rw [← co_none_eq_theta_constant2 hT.1, div_mul_comm]
    refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
    filter_upwards [d1] with s s2
    rw [div_mul_cancel₀ _ s2, co_none_eq_theta_constant2 (hT.1.add ((sym_is_symm2 w).smul s))]
    rfl
  refine ⟨sym w, sym_is_symm2 w, t0, fun ⟨o, c⟩ => ?_⟩
  have a1 := (main (o, c)).fun_div (main (o, c₀ o)) (by simpa using ⟨n1 o, n0⟩)
  rw [hVZeroOfYEq (o, c₀ o) _ ((u0 o).trans ((u0 none).symm.trans (cn _))), zero_smul, add_zero, ← ye (o, c₀ o), u0, mul_zero,
    sub_zero, mul_one, one_pow, div_one] at a1
  have a2 := hasDerivAt_theta_ratio (τ := tau2 T) hT.2 (localLift T o) (localLift (sym w) o) (s := 0) (c₁ := c₀ o) (by
    rw [zero_smul, add_zero]; exact left_ne_zero_of_mul (co_eq_theta_mul_exp (M := M) hT.1 o _ ▸ n1 o)) c
  rw [← hTauEq, ← hLocalLiftEq]
  refine (a1.unique (a2.congr_of_eventuallyEq ?_)).trans (by rw [zero_smul, add_zero])
  filter_upwards [d1] with s s2
  rw [div_div_div_cancel_right₀ s2, ← deform_zero_quadratic, theta_coord_ratio_deform_eq hT ⟨sym_is_symm2 w, t0⟩ isSymm_zero]

end ZilberPink3.matrixTracedHeight
