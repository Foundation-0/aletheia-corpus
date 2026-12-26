/- Reading edition
Combines many previously established inputs, including local chart algebraicity,
perturbation bounds, valuation bridges, growth bounds and projective embeddings, to deduce
the main target statement.
-/

import P.PureShimura.A.AssemblyOfThetaAlgebraicityResult
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.P.PeriodMapEffectiveStatements
import P.PureShimura.T.ThetaQuotientRationalityStatement
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix Filter Topology W.Closure4 ModelValuationsAndHeights.A
open MvPolynomial (eval X aeval)
open Siegel2 (CoordinateFamily MatrixFamily siegelProof periodGraphInclusion conjugateTauMatrix gram_bounds thetaConstantAtLevel NonzeroScalarProportional LayeredIndex)
open W (realSquareMatrix IsTrivialOn isIrreducibleDatum Int domainComplexDimension AdmissibleExtension)
open EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
open ModelValuationsAndHeights (point2 SampleDomain)
open ModelValuationsAndHeights.K (complementDigitSum)
open H (blockMinGram_pos)
open ModularFunctionBounds.GradedRelations (mem_coefficientSpace_iff2 isAut_unipotent_real)
theorem final_assembly_of_inputs2 (hDistLe6 : PureShimuraBounds2.WeightedTensor.ThetaBaseExistence) (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (lw : PureShimuraBounds2.WeightedTensor.FrobeniusGradingExists) (fl : Siegel2.AlgebraicLocusFromLocalCharts) (overflow_le_bucket_capacity : F.SpecialLieStructure) (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (mu : nearIntegerCongruenceMembership) (huSpec3 : periodMapEquivariance) (hTransferInput3 : automorphicFormGrowthBound) (fg : ModularFunctionBounds.ProjectiveEmbeddingFromForms)
    (hCoordTransfer2 : InvariantFormDimensionBound) (bp : BoundedWeightDominatingSections) (pr : QuotientGrowthBound) : thetaQuotientRationalityStatement := fun g => by
  obtain ⟨M₀, m0, lv⟩ := lw g
  obtain ⟨M₁, m1, mu⟩ := mu g
  obtain ⟨M₂, hMTwoPos, hTransferInput3⟩ := hTransferInput3 g
  refine ⟨M₀ * M₁ * M₂, by positivity, fun M M0 coordWeight D r τ B q p b 𝒥 Γ Y d prodB p0 s h exceptionRate minActivity L sp => ?_⟩
  have n0 : 0 < 3 * d := mul_pos three_pos sp.1
  have d0 := dvd_of_mul_right_dvd coordWeight
  replace hTransferInput3 := hTransferInput3 M M0 (dvd_of_mul_left_dvd coordWeight) D r τ B q
  obtain ⟨lvData, L₀⟩ := lv M M0 (dvd_of_mul_right_dvd d0)
  obtain ⟨𝒯, L'⟩ := lv _ (mul_pos M0 n0) ((dvd_of_mul_right_dvd d0).mul_right _)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hLZeroLast⟩ := id L₀
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hLLast⟩ := id L'
  obtain ⟨β, hβ⟩ := (monoElt D).1
  obtain ⟨cd, c⟩ := ModelValuationsAndHeights.K.ex monoElt hβ
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := exists_congruence_subgroup_lift huSpec3 s h (N := 3 * (2 * (M * (3 * d)) ^ 2)) (by positivity)
  have L₂ := gradingRep_inf_mul L L₁
  have mv : ∀ γ ∈ Γ ⊓ Γ₁, SingleStepContraction D p b τ 𝒥 (M * (3 * d)) γ := fun γ a => (u γ a.2).elim fun δ e => transport_of_congruent_symplectic_lift h exceptionRate L' n0 minActivity (L.1 a.1)
    (((Siegel2.theta_level_group_properties g _ 𝒯 L').1 δ).1 ((mu _ (mul_pos M0 n0) ((dvd_of_mul_left_dvd d0).mul_right _)).2 δ fun i j =>
      (Int.natCast_dvd_natCast.2 (Dvd.intro_left 3 rfl)).trans (e.1 i j)))
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro _ rfl)).trans (e.1 i j)) fun y m => e.2 y m.1
  have sz := fun x y => exists_element_of_equal_values h exceptionRate L' n0 minActivity (x := x) (y := y) L.1 (mul_comm d 3).dvd sp
  have hAdjoint := fun k f (a : D.IsAutomorphicForm 3 (p * k) f) => (hTransferInput3 p b 𝒥 s h exceptionRate).2 _ 1 k f ⟨le_rfl, by simp⟩ (mem_coefficientSpace_iff2.2 a)
  have hAdjointAt := fun y => hJT h exceptionRate (y := y)
  have fn := fun k f γ y (v : SingleStepContraction D p b τ 𝒥 (M * (3 * d)) γ) => v.contraction_scaling h exceptionRate (k := k) (f := f) (y := y) L.1
  have hCompactBound : ∀ T ∈ 𝒯, ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖thetaConstantAtLevel (M * (3 * d)) (τ y)‖ ^ 4 ^ g ≤
      ‖eval (thetaConstantAtLevel (M * (3 * d)) (τ y)) (∏ i ∈ T, X i)‖ → ∃ y' ∈ K, ∃ γ ∈ Γ ⊓ Γ₁, y = act2 γ y' := fun T t ε e0 => by
    obtain ⟨K₀, hKZeroSub, hKZeroCompact, hLowerBound⟩ := Siegel2.local_log_approximation_separation g _ 𝒯 L' ε e0
    obtain ⟨ρ, hRhoBound⟩ := hKZeroCompact.exists_bound_of_continuousOn (f := nu2 M) (((((continuousOn_pi.2 fun i => (hLZeroLast.holomorphic i).continuousOn :
      ContinuousOn (thetaConstantAtLevel M) (siegelProof g)).norm.pow 2).pow 2).mul (continuous_id.matrix_map Complex.continuous_im).matrix_det.continuousOn).mono hKZeroSub)
    refine (exists_compact_reps_of_nu_le h exceptionRate bp pr s c p0 L₂ hAdjoint ρ).imp fun K => And.imp_right (And.imp_right fun a y m l => a y m ?_)
    obtain ⟨δ, -, σ, o, e⟩ := hLowerBound T t _ (periodPoint_mem_siegel h m) (by simpa only [map_prod, MvPolynomial.eval_X, Siegel2.ratIndicator] using l)
    rw [e, invariant_under_symplectic L₀ δ (hKZeroSub o)]
    exact (le_abs_self _).trans (hRhoBound σ o)
  have hz : ∀ i, D.IsHolomorphicAtIdentity fun y => thetaConstantAtLevel (M * (3 * d)) (τ y) i := fun i => holomorphic_comp_period_map h exceptionRate (u := (thetaConstantAtLevel _ · i)) (hLLast.holomorphic i)
  have nz : ∀ y ∈ D.X, thetaConstantAtLevel (M * (3 * d)) (τ y) ≠ 0 := fun y m => (Siegel2.theta_level_group_properties g _ 𝒯 L').2.2.2.1 _ (periodPoint_mem_siegel h m)
  have hProdNonzero : ∀ y ∈ D.X, ∃ T ∈ 𝒯, eval (thetaConstantAtLevel (M * (3 * d)) (τ y)) (∏ i ∈ T, X i) ≠ 0 := fun y m => by
    simpa only [map_prod, MvPolynomial.eval_X] using hLLast.ratIndicator _ (periodPoint_mem_siegel h m)
  have hh : ∀ T ∈ 𝒯, (∏ i ∈ T, X i : MvPolynomial _ ℂ).IsHomogeneous (4 ^ g) := fun T t => by
    simpa [hLLast.card T t] using MvPolynomial.IsHomogeneous.prod T X (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i
  have im := fun y m => (Siegel2.chart_pullback_and_cone_immersion g _ 𝒯 L' _ _ _ _ _ (by rintro _ ⟨v, a, rfl⟩; exact periodPoint_mem_siegel h (c.mem _ a).1)
    (holomorphic_local_chart h c (fun i j => holomorphic_comp_period_map h exceptionRate (u := (· i j)) (by unfold Siegel2.IsHolomorphicOnSiegel; simp only [of_apply]; fun_prop)) (y := y) m)).2
  have hHomogBound : ∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous (2 * b * j) → coefficientSpace D (Γ ⊓ Γ₁) 1 (p * j) fun y =>
      𝒥 y ^ j * eval (thetaConstantAtLevel (M * (3 * d)) (τ y)) P := fun j P a => mem_coefficientSpace_iff2.2 ⟨(hTransferInput3 _ _ _ s h (thetaChar_pow exceptionRate j)).1 _ n0 P (mul_assoc 2 b j ▸ a),
    fun γ o y m => by
      obtain ⟨t, -, t1, t2⟩ := mv γ o y m
      beta_reduce
      rw [t1, FieldPredicate2.eval_smul_of_isHomogeneous11 a, pow_mul, pow_mul _ p, ← mul_assoc, ← mul_pow, t2, mul_pow, mul_assoc]⟩
  have it : ∀ k f, coefficientSpace D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) fun y => thetaConstantAtLevel (M * (3 * d)) (τ y) :=
    fun k f a => lagrangeInterpolant (up n0) hAdjointAt (by
      simp only [theta_up_level_eq]
      exact (fg D _ _ p _ (totalVariationDistance D τ M b 𝒥) s L₂ p0 (fun i => by
        simpa only [mul_one, pow_one, map_pow, MvPolynomial.eval_X, theta_up_level_eq, totalVariationDistance] using hHomogBound 1 (X (up n0 i) ^ (2 * b * 1))
          (MvPolynomial.isHomogeneous_X_pow _ _)) hAdjoint).2 Γ Y k f L a)
  have ir := ModularFunctionBounds.GradedRelations.exists_torsion_mul_eval_ne_zero overflow_le_bucket_capacity D
  obtain ⟨Δ, hd⟩ := exists_dimension_bound_of_weighted_forms hCoordTransfer2 s ir L₂ (mul_pos two_pos prodB) p0 hz (nz _ EntrywiseAnalyticAt.P.base_point_mem_domain) hAdjointAt hHomogBound
  intro z
  have hTransfer : ∀ {σ : Type} [Fintype σ] (w : σ → ℕ) (u : Vec2 D.n ℝ → σ → ℂ) (ι : _ → σ), (∀ y, u y ∘ ι = z y) → (∀ o, D.IsHolomorphicAtIdentity (u · o)) →
      IsDomain (CoordinateRing5 D.X w u) ∧ ContinuousOn u D.X ∧ ∀ y ∈ D.X, LocalAlgebraicChart D.X u ι y fun v => point2 D β (cd y + v) := fun w u ι e a =>
    ⟨cone_ring_isDomain (fun _ _ P P' _ _ o => ir _ _ (ModelValuationsAndHeights.K.analytic_eval (RingHom.id ℂ) a P) (ModelValuationsAndHeights.K.analytic_eval (RingHom.id ℂ) a P') fun y m =>
      (map_mul (eval (u y)) P P').symm.trans (o y m)) ⟨_, EntrywiseAnalyticAt.P.base_point_mem_domain⟩, continuousOn_pi.2 fun o => c.continuous_level_four_map (a o), fun y m =>
      have o : cd y + 0 ∈ SampleDomain D β := by simpa using (c.inv y m).1
      ⟨by simpa using (c.inv y m).2, ((continuous_const_add _).continuousAt.eventually_mem (c.op.mem_nhds o)).mono fun v q => (c.mem _ q).1,
        fun i => AnalyticAt.comp (f := (cd y + ·)) (c.hAnalytic2 (a i) _ o) (analyticAt_const.add analyticAt_id), by
          simp only [e]; exact im y m⟩⟩
  refine ⟨fun y m => ?_, fun k f a => ⟨it k f a, ?_⟩⟩
  · obtain ⟨T, t, h0⟩ := hProdNonzero y m
    obtain ⟨_, hUCont2, ch⟩ := hTransfer 1 z id (fun _ => rfl) hz
    have hProdBound : CompactRepresentativesProperty D.X 1 z id (4 ^ g) (∏ i ∈ T, X i) := fun ε e0 => (hCompactBound T t ε e0).imp fun K k => ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m l
      let ⟨σ, _, hComp10, _⟩ := mv γ g1 y' (k.1 o)
      ⟨y', o, σ, g2 ▸ hComp10.trans (productCoeff_comp_eq_smul (w := 1) (u := z) (ι := id) (fun _ => rfl) σ y').symm⟩⟩
    rw [← FieldPredicate2.closure_eq_homogeneous_vanishing]
    refine exists_injective_analytic_cone_chart hUCont2 nz (hh T t) hProdBound (mem_natSmulCancels_of_eval_ne_zero (ι := id) (fun _ => rfl) hUCont2 nz (hh T t) hProdBound fl (by positivity) hd (fun T _ => ModelValuationsAndHeights.A.gen T)
      fun y m => ⟨_, ch y m⟩) m h0 (ch y m) fun x o e => ?_
    obtain ⟨γ, g1, rfl, g2⟩ := sz x y o m e
    have hComp10 := fun y => EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (y := y) (isAut_unipotent_real (L.1 g1))
    refine ⟨fun v => cd (act2 γ v) - cd (act2 γ x), tendsto_sub_nhds_zero_iff.2 (c.cc.comp
      (continuous_const.matrix_mulVec continuous_id).continuousOn hComp10 x o), fun v a => ?_⟩
    rw [add_sub_cancel, (c.inv _ (hComp10 v a)).2]
    exact (g2 v a).imp fun _ b => ⟨b.1, b.2.1⟩
  obtain ⟨T, t, h0⟩ := hProdNonzero _ EntrywiseAnalyticAt.P.base_point_mem_domain
  obtain ⟨u, e1, e2⟩ : ∃ u : Vec2 D.n ℝ → Option _ → ℂ, (fun y => f y / 𝒥 y ^ k) = (u · none) ∧ z = (u · ∘ some) :=
    ⟨fun y o => o.elim (f y / 𝒥 y ^ k) (z y), rfl, rfl⟩
  have hCompose := fun y => (congrFun e2 y).symm
  obtain ⟨_, hUCont2, ch⟩ := hTransfer (optionWeights (2 * b * k)) u some hCompose fun o => o.rec (e1 ▸ EntrywiseAnalyticAt.P.holomorphic_div_pow (mem_coefficientSpace_iff2.1 a).1.1 exceptionRate.holomorphic.1 hAdjointAt k) fun i =>
    (funext fun y => congrFun (hCompose y) i : (u · (some i)) = _) ▸ hz i
  have pi := productCoeff_comp_eq_smul (w := optionWeights (2 * b * k)) (u := u) (ι := some) fun _ => rfl
  have mu : ∀ γ ∈ Γ, SingleStepContraction D p b τ 𝒥 (M * (3 * d)) γ → ∀ y ∈ D.X, ∃ σ, u (act2 γ y) = productCoeff (optionWeights (2 * b * k)) u (σ, y) := fun γ o v y m =>
    (fn k f γ y v o a m).imp fun σ e => funext fun i => i.rec ((congrFun e1 _).symm.trans (e.2.2.trans (congrArg _ (congrFun e1 y))))
      (congrFun ((hCompose _).trans (e.2.1.trans ((pi σ y).trans (congrArg _ (hCompose y))).symm)))
  have all : ∀ T, W.Closure4.approxClosure T → (∀ i, toCoordinateRing4 D.X (optionWeights (2 * b * k)) u (X (some i)) ∈ T) → ∀ x, x ∈ T := fun T t o => ModelValuationsAndHeights.A.gen T fun i =>
    i.rec (mem_of_integral_homogeneous (a := 1) (k := 2 * b * k) (fun i => MvPolynomial.isWeightedHomogeneous_X ℂ _ (some i))
      ((one_mul (2 * b * k)).symm ▸ MvPolynomial.isWeightedHomogeneous_X ℂ _ none) (by
        have : Int D.X Set.univ _ _ z := it k f a
        rw [e1, e2] at this
        simp only [MvPolynomial.eval_X]
        exact this) t o) o
  have nu : ∀ y ∈ D.X, u y ∘ some ≠ 0 := fun y m => (hCompose y).trans_ne (nz y m)
  have hTheta := mem_natSmulCancels_of_eval_ne_zero (w := optionWeights (2 * b * k)) (ι := some) (fun _ => rfl) hUCont2 nu (hh T t) (fun ε e0 => (hCompactBound T t ε e0).imp fun K k =>
    ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m (by rwa [hCompose] at l)
      ⟨y', o, g2 ▸ mu γ g1.1 (mv γ g1) y' (k.1 o)⟩⟩) fl (by positivity) (e2.subst (motive := fun z => DegreeBound4 D.X 1 z (domainComplexDimension D) Δ) hd) all
      fun y m => ⟨_, ch y m⟩
  simp only [congrFun e1, ← hCompose]
  refine denominator_mul_inv_height_pow_le all EntrywiseAnalyticAt.P.base_point_mem_domain (by rwa [hCompose]) ?_
  rintro _ ⟨y, m, s, rfl⟩ x' o v e
  obtain ⟨y', m', s', rfl⟩ := hTheta x' o (e ▸ v)
  replace e := (pi s' y').symm.trans (e.trans (pi s y))
  have s0 : s ≠ 0 := fun o => v ((congrArg (eval · _) (pi s y)).trans (by
    rw [FieldPredicate2.eval_smul_of_isHomogeneous11 (hh T t), o, zero_pow (by positivity), zero_mul]))
  have s1 : s' ≠ 0 := left_ne_zero_of_smul (e.trans_ne (smul_ne_zero s0 (nu y m)))
  obtain ⟨γ, g1, rfl, g2⟩ := sz y y' m m' ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, show z y' = _ • z y by
    rw [← hCompose, ← hCompose, mul_smul, ← e, inv_smul_smul₀ s1]⟩
  obtain ⟨σ, hComp10⟩ := mu γ g1 g2 y m
  rw [hComp10, pi, smul_smul] at e
  funext o
  rw [hComp10, productCoeff, ← mul_assoc, ← mul_pow, smul_left_injective ℂ (nu y m) e]
end PureShimura2.SubdataAndModularForms.U
