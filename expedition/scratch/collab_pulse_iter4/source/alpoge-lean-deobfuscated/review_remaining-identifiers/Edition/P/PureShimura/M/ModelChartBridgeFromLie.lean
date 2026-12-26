/- Reading edition
Uses bounded domain realization and period compatibility to show the chart dimension
equals the coordinate count and deduces the model chart reduction bridge from these
Lie-theoretic inputs.
-/

import P.PureShimura.M.ModelValuationInterfaceStatements
import P.PureShimura.W.WronskianJacobianDeterminants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.ModelChartBridge
open Matrix FunctionalTranscendence FunctionalTranscendence.HasBoundedAnnihilatingPolynomial FunctionalTranscendence.WronskianJacobian W

theorem chart_dim_eq_coordinate_count (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) {D : Datum2} (c : ThetaCoordinateChange D) : domainComplexDimension D = c.N := by
  let R := realPartLm D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ
  have inj : Function.Injective R := fun v w e => c.op.2.2.2.1 (by
    rw [← (re_mem_pp_of_eigen (adjoint_mulVec_basis_eq_neg_I c v)).2, ← (re_mem_pp_of_eigen (adjoint_mulVec_basis_eq_neg_I c w)).2]
    exact congrArg _ e)
  have hRangeEq : LinearMap.range R = Lie.pp D.L D.y₀ := le_antisymm (by rintro _ ⟨v, rfl⟩; exact (re_mem_pp_of_eigen (adjoint_mulVec_basis_eq_neg_I c v)).1) fun b hb => by
    obtain ⟨w, hw⟩ := WronskianJacobian.span_bounded_elements_eq_top c hc ce (Lie.residue_partition_sum_mem D.L D.y₀ b)
    exact ⟨w, by show realPartLm _ (c.B *ᵥ w) = b; rw [hw, holoProj_eq_self_of_eigen (ad_J_mulVec_lift_eq_neg_I hb), Lie.residue_partition_sum_mem, re_ofReal_add_I]⟩
  have := LinearMap.finrank_range_of_inj inj
  rw [hRangeEq, (hc _ D.L D.y₀ D.mem).2.2.2.2.1, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact Nat.eq_of_mul_eq_mul_left two_pos this

theorem model_chart_reduction_bridge_holds (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (height_bound_of_offdiag : PeriodCoordinateTopology) : ModelChartReductionBridge := by
  intro D
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have hN := chart_dim_eq_coordinate_count hc ce c
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  refine ⟨⟨fun i => c.B *ᵥ Pi.basisFun ℂ _ (i.cast hN), ((Pi.basisFun ℂ _).linearIndependent.comp _ (Fin.cast_injective hN)).map'
    c.B.mulVecLin (LinearMap.ker_eq_bot.2 c.op.2.2.2.1), fun i => holoProj_eq_self_of_eigen (adjoint_mulVec_basis_eq_neg_I c _)⟩, inj, fun β hβ => ?_⟩
  choose w hw using fun i => WronskianJacobian.span_bounded_elements_eq_top c hc ce (β i)
  have hMulVecCombination : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ i, v i • β i := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, hβ.2]
  let T := (LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' e =>
    hβ.1.fintypeLinearCombination_injective (((hMulVecCombination v).symm.trans (congrArg _ e)).trans (hMulVecCombination v'))) (by simp [hN])).toContinuousLinearEquiv
  have hMulVecExpansion : ∀ v, c.B *ᵥ T v = ∑ i, v i • β i := hMulVecCombination
  have e1 : ∀ v, T v ∈ c.Ω → D.co D.y₀ (c.pt (T v)) = ∑ i, v i • β i := fun v hWitness => by
    rw [← (c.bij.2 _ (c.bij.1 _ hWitness).1).2.2, (c.bij.1 _ hWitness).2, hMulVecExpansion]
  have hO : SampleDomain D β = T ⁻¹' c.Ω := Set.ext fun v => ⟨fun ⟨y, hy, e⟩ => by
    rw [Set.mem_preimage, ← c.op.2.2.2.1 ((c.bij.2 y hy).2.2.trans (e.trans (hMulVecExpansion v).symm))]
    exact (c.bij.2 y hy).1, fun hWitness => ⟨_, (c.bij.1 _ hWitness).1, e1 v hWitness⟩⟩
  rw [hO]
  refine ⟨c.op.1.preimage T.continuous, c.op.2.1.linear_preimage (T.toLinearMap.restrictScalars ℝ),
    T.antilipschitz.isBounded_preimage c.op.2.2.1, (c.hAnalytic2.1.continuousOn.comp T.continuous.continuousOn fun _ h => h).congr
      fun v hWitness => ?_, fun y => T.symm (c.cd y), T.symm.continuous.comp_continuousOn c.hAnalytic2.2, fun y hy => ?_⟩
  · rw [point2, ← e1 v hWitness]
    exact inj.leftInvOn_invFunOn (c.bij.1 _ hWitness).1
  · rw [← hMulVecExpansion, T.apply_symm_apply, (c.bij.2 y hy).2.2]

end PureShimura2.ModelValuationsAndHeights.ModelChartBridge
