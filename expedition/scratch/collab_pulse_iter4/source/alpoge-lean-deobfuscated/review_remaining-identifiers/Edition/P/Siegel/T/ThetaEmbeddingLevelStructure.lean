/- Reading edition
Develops differentiability and transformation laws of theta values under symplectic
action, nonvanishing of frame products and rigidity of directions, and combines these to
supply level structure and base existence statements.
-/

import P.Siegel.T.ThetaCharacteristicReindexing
import P.Siegel.T.ThetaTorsionDensityAndFiberRelation
import P.AbelianHeights.T.ThetaAnalysisAndWeightedRelations
import P.AbelianHeights.S.SiegelReductionAndWeightedCardinality
import P.AbelianHeights.R.ReducedChartPartialInversion

set_option autoImplicit false

noncomputable section
namespace Siegel2.Relations2
open ArithmeticCore.AbelianHeights2 Matrix Complex MvPolynomial

variable {g : ℕ}

theorem adapted_polynomial_basis3 : AdaptedPolynomialBasis := by
  intro g
  obtain ⟨c, hc, h⟩ := exists_uniform_siegel_reduction g
  refine ⟨c, hc, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ, h1, h2, h3, h4⟩ := h τ hτ
  exact ⟨⟨γ, hγ⟩, (symplectic_action_well_defined g γ hγ τ hτ).2.1, h1,
    fun i j => (h2 i j).trans (min_le_left _ _), h3, h4⟩

theorem theta_zero_locus_in_image : coneFromIdealWithMonomial :=
  theta_result_of_step_aux (step_aux_of_reduction symplectic_action_well_defined exists_uniform_siegel_reduction)

theorem chart_symmetric_shift (τ : CoordinateFamily g) {Δ : CoordinateFamily g} (hΔ : Δ.IsSymm) (s : ℂ) :
    perturbedPeriod τ (s • symmetricMatrixCoords Δ) = τ + s • Δ := by
  have := matrix_of_symmetric_coords hΔ
  rw [symmetricMatrixOfCoords] at this
  rw [perturbedPeriod]
  conv_rhs => rw [← this, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_assoc]

theorem theta_constant_differentiable_at (M : ℕ) {τ : CoordinateFamily g} (hτ : sourceSiegel τ) (c : ThetaCharacteristic g M) :
    DifferentiableAt ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0 := by
  obtain ⟨ε, hε, -, h⟩ := thetaConstant_contDiff_perturbation g M τ hτ
  exact ((h c).contDiffAt (Metric.ball_mem_nhds _ hε)).differentiableAt one_ne_zero

theorem deriv_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ} (hF : DifferentiableAt ℂ F 0)
    (v : E) : deriv (fun s : ℂ => F (s • v)) 0 = fderiv ℂ F 0 v := by
  have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have h2 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • v) := by rw [zero_smul]; exact hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv

section Level
variable {M : ℕ} [NeZero M]

theorem theta_value_differentiable_on (i : LayeredIndex g M) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => thetaConstantAtLevel M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ siegelProof g} := by
  intro τ₀ h₀
  have h1 : DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => symmetricMatrixCoords (Matrix.of τ - Matrix.of τ₀)) τ₀ := by
    refine differentiableAt_pi.2 fun p => ?_
    by_cases hp : p.1.1 = p.1.2
    · simp only [symmetricMatrixCoords, if_pos hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
    · simp only [symmetricMatrixCoords, if_neg hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
  have h2 : DifferentiableAt ℂ (fun t => thetaConstant M (perturbedPeriod (Matrix.of τ₀) t) (selectCoordinateBlock i))
      (symmetricMatrixCoords (Matrix.of τ₀ - Matrix.of τ₀)) := by
    have : symmetricMatrixCoords (Matrix.of τ₀ - Matrix.of τ₀) = 0 := by
      ext p; simp [symmetricMatrixCoords]
    rw [this]; exact theta_constant_differentiable_at M h₀ _
  have e : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ siegelProof g}, thetaConstantAtLevel M (Matrix.of τ) i = logDeriv2 i *
      thetaConstant M (perturbedPeriod (Matrix.of τ₀) (symmetricMatrixCoords (Matrix.of τ - Matrix.of τ₀))) (selectCoordinateBlock i) := by
    intro τ hτ
    have := chart_symmetric_shift (Matrix.of τ₀) (hτ.1.sub h₀.1) 1
    rw [one_smul, one_smul, add_sub_cancel] at this
    rw [this, theta_eq_phase_mul_constant]
  exact ((h2.comp τ₀ h1).const_mul (logDeriv2 i)).differentiableWithinAt.congr e (e τ₀ h₀)

theorem theta_transformation_law (h2 : 2 ∣ M) (γ : SubFamily g) : ∃ (π : LayeredIndex g M ≃ LayeredIndex g M) (ζ : LayeredIndex g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ (∀ T ∈ admissibleFamilies g M, T.map π.toEmbedding ∈ admissibleFamilies g M) ∧ ∀ τ ∈ siegelProof g, ∃ s : ℂ,
      s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
        ∀ i, thetaConstantAtLevel M (act2 γ.1 τ) (π i) = s * ζ i * thetaConstantAtLevel M τ i := by
  obtain ⟨σ, ζ, hζ, hT, h⟩ := frame_transform_of_symplectic_action symplectic_action_well_defined g M h2
    (Nat.pos_of_ne_zero (NeZero.ne M)) γ.1 γ.2
  refine ⟨(selectCoordinateBlock.trans σ.symm).trans selectCoordinateBlock.symm, fun i => logDeriv2 (selectCoordinateBlock.symm (σ.symm (selectCoordinateBlock i))) * ζ (σ.symm (selectCoordinateBlock i)) / logDeriv2 i,
    fun i => by rw [div_pow, mul_pow, phase_pow_eq_one, phase_pow_eq_one, hζ]; simp, fun T hT' => ?_, fun τ hτ => ?_⟩
  · have hb := ((Set.toFinite {T : Finset (ThetaCharacteristic g M) | isCompleteCharacteristicSystem M T}).injOn_iff_bijOn_of_mapsTo
      (f := Finset.map σ.toEmbedding) fun T h => hT T h).1 (Finset.map_injective _).injOn
    obtain ⟨T', h1, e⟩ := hb.2.2 ((frame_set_iff_map T).1 (mem_halfCharacteristicSets.1 hT'))
    have e' : T.map ((selectCoordinateBlock.trans σ.symm).trans selectCoordinateBlock.symm).toEmbedding = T'.map selectCoordinateBlock.symm.toEmbedding := by
      ext c
      have := Finset.ext_iff.1 e (σ (selectCoordinateBlock c))
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply, Equiv.symm_symm]
      exact this.symm
    rw [e']
    exact mem_halfCharacteristicSets.2 (frame_set_of_map_symm T' h1).1
  · obtain ⟨s, hs, e⟩ := h τ hτ
    refine ⟨s, ?_, fun i => ?_⟩
    · rw [show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul, hs]; rfl
    · have := e (σ.symm (selectCoordinateBlock i))
      rw [σ.apply_symm_apply] at this
      have ho := blockVector_ne_zero i
      rw [theta_eq_phase_mul_constant, theta_eq_phase_mul_constant]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [show act2 γ.1 τ = symplecticAction2 γ.1 τ from rfl, this]
      field_simp

theorem exists_frame_prod_ne_zero (h4 : 4 ∣ M) (τ : CoordinateFamily g) (hτ : τ ∈ siegelProof g) : ∃ T ∈ admissibleFamilies g M, ∏ i ∈ T, thetaConstantAtLevel M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := exists_nonvanishing_theta_subset g M (Nat.pos_of_ne_zero (NeZero.ne M)) h4 τ hτ
  refine ⟨_, mem_halfCharacteristicSets.2 (frame_set_of_map_symm T hT).1, ?_⟩
  rw [prod_eq, (frame_set_of_map_symm T hT).2, rescale_theta_eq_constant]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => blockVector_ne_zero i) h

theorem direction_eq_zero_of_deriv_proportional (hIndexJ : ∀ τ : CoordinateFamily g, sourceSiegel τ → ∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0) (τ : CoordinateFamily g)
    (hτ : τ ∈ siegelProof g) (Δ : CoordinateFamily g) (s : ℂ) (hΔ : Δ.IsSymm)
    (h : ∀ i, deriv (fun t : ℂ => thetaConstantAtLevel M (τ + t • Δ) i) 0 = s * thetaConstantAtLevel M τ i) : Δ = 0 := by
  classical
  obtain ⟨f, hf⟩ := hIndexJ τ hτ
  have key : ∀ c : ThetaCharacteristic g M, thetaConstant M τ c * -s +
      ∑ p, normalizedThetaDerivative M τ c p * (2 * Real.pi * I * symmetricMatrixCoords Δ p) = 0 := by
    intro c
    obtain ⟨i, rfl⟩ := selectCoordinateBlock.surjective c
    have h1 := h i
    simp only [theta_eq_phase_mul_constant, deriv_const_mul_field', ← chart_symmetric_shift τ hΔ] at h1
    rw [deriv_line (theta_constant_differentiable_at M hτ (selectCoordinateBlock i))] at h1
    have h2 : ∀ p, normalizedThetaDerivative M τ (selectCoordinateBlock i) p * (2 * Real.pi * I) =
        fderiv ℂ (fun t => thetaConstant M (perturbedPeriod τ t) (selectCoordinateBlock i)) 0 (Pi.single p 1) := by
      intro p
      rw [normalizedThetaDerivative, div_mul_cancel₀ _ two_pi_I_ne_zero, ← deriv_line (theta_constant_differentiable_at M hτ (selectCoordinateBlock i))]
      have : ∀ t : ℂ, perturbedPeriod τ (t • (Pi.single p 1 : SymmetricIndex g → ℂ)) = τ + t • symmetricDirection p := by
        intro t
        simp [perturbedPeriod, Pi.single_apply]
      simp only [this]
    have h3 : symmetricMatrixCoords Δ = ∑ p, symmetricMatrixCoords Δ p • (Pi.single p 1 : SymmetricIndex g → ℂ) := by
      ext p; simp [Pi.single_apply]
    rw [h3, map_sum] at h1
    simp only [map_smul, smul_eq_mul, ← h2] at h1
    refine mul_left_cancel₀ (blockVector_ne_zero i) ?_
    rw [mul_add, show ∑ p, normalizedThetaDerivative M τ (selectCoordinateBlock i) p * (2 * Real.pi * I * symmetricMatrixCoords Δ p) =
      ∑ p, symmetricMatrixCoords Δ p * (normalizedThetaDerivative M τ (selectCoordinateBlock i) p * (2 * Real.pi * I)) from
        Finset.sum_congr rfl fun p _ => by ring, h1]
    ring
  have hVecZero := Matrix.eq_zero_of_mulVec_eq_zero hf
    (v := fun o : Option (SymmetricIndex g) => o.elim (-s) fun p => 2 * Real.pi * I * symmetricMatrixCoords Δ p)
    (funext fun r => by
      rw [mulVec, dotProduct, Fintype.sum_option]
      exact key (f r))
  have h0 : symmetricMatrixCoords Δ = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hVecZero (some p))).resolve_left two_pi_I_ne_zero
  rw [← matrix_of_symmetric_coords hΔ, h0]
  simp [symmetricMatrixOfCoords]

omit [NeZero M] in
theorem theta_related_of_mem_level {γ : SubFamily g} (h : γ ∈ diagonal_equalizer_stable g M) : ∀ τ ∈ siegelProof g, NonzeroScalarProportional (thetaConstantAtLevel M τ) (thetaConstantAtLevel M (act2 γ.1 τ)) := by
  have hS := symplectic_action_well_defined2 g
  have hM := siegel_action_properties2 g
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by
      rw [show act2 (1 : SubFamily g).1 τ = τ from identity_acts_trivially g τ, one_smul]⟩
  | mul γ δ _ _ h1 h2 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h2 τ hτ
    obtain ⟨r, hr, e'⟩ := h1 (act2 δ.1 τ) (hS _ _ δ.2 hτ).2
    exact ⟨r * s, mul_ne_zero hr hs, by
      rw [show act2 (γ * δ).1 τ = act2 γ.1 (act2 δ.1 τ) from (hM _ _ _ γ.2 δ.2 hτ).1, e', e, smul_smul]⟩
  | inv γ _ h1 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h1 (act2 γ⁻¹.1 τ) (hS _ _ γ⁻¹.2 hτ).2
    rw [← show act2 (γ * γ⁻¹).1 τ = act2 γ.1 (act2 γ⁻¹.1 τ) from (hM _ _ _ γ.2 γ⁻¹.2 hτ).1, mul_inv_cancel,
      show act2 (1 : SubFamily g).1 τ = τ from identity_acts_trivially g τ] at e
    exact ⟨s⁻¹, inv_ne_zero hs, by rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

end Level

theorem theta_base_exists : ThetaBaseEventually := by
  intro g c hc
  obtain ⟨M₁, h₁⟩ := thetaConstant_bounds_reduced g c hc
  obtain ⟨M₂, p₂, h₂⟩ := theta_zero_locus_in_image g
  obtain ⟨M₃, p₃, h₃⟩ := theta_fiber_symplectic_relation g
  obtain ⟨M₄, p₄, h₄⟩ := theta_series_congruence_transform g 2 le_rfl
  obtain ⟨M₅, p₅, h₅⟩ := exists_nonzero_theta_frame g
  refine ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄ * M₅, by positivity, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hFourDvd : 4 ∣ M := dvd_trans ⟨(M₁ + 1) * M₂ * M₃ * M₄ * M₅, by ring⟩ hd
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hFourDvd
  replace h₁ := h₁ M (Nat.le_of_succ_le (Nat.le_of_dvd hM
    (dvd_trans (⟨4 * M₂ * M₃ * M₄ * M₅, by ring⟩ : M₁ + 1 ∣ _) hd)))
  replace h₂ := h₂ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₃ * M₄ * M₅, by ring⟩ hd)
  replace h₃ := h₃ M hM (dvd_trans ⟨2 * (M₁ + 1) * M₂ * M₄ * M₅, by ring⟩ hd)
  replace h₄ := h₄ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₅, by ring⟩ hd) d2
  replace h₅ := h₅ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄, by ring⟩ hd)
  refine ⟨hFourDvd, theta_value_differentiable_on, fun T hT => card_frame_set_eq (mem_halfCharacteristicSets.1 hT), theta_transformation_law d2, exists_frame_prod_ne_zero hFourDvd, ?_, ?_, ?_, ?_,
    direction_eq_zero_of_deriv_proportional h₅⟩
  · obtain ⟨C, δ, hδ, h⟩ := h₁
    refine ⟨C, δ, hδ, fun τ ⟨hτ, r1, r2, hImageEq, hBoundExtra⟩ => ?_⟩
    obtain ⟨⟨c', k1_2⟩, k2, hLower8⟩ := h τ hτ
      ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), hImageEq, hBoundExtra⟩
    refine ⟨⟨selectCoordinateBlock.symm c', ?_⟩, fun i => ?_, fun T hT => ?_⟩
    · rwa [theta_eq_phase_mul_constant, norm_mul, norm_phase_eq_one2, one_mul, Equiv.apply_symm_apply]
    · rw [theta_eq_phase_mul_constant, norm_mul, norm_phase_eq_one2, one_mul]; exact k2 _
    · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_phase_eq_one2 i, one_mul, rescale_theta_eq_constant]
      exact hLower8 _ ((frame_set_iff_map T).1 (mem_halfCharacteristicSets.1 hT))
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toScaledCoord x) (fun P hHomogeneous => by
        show eval (toScaledCoord x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, hQHomog⟩ := ConeMap.isForm_comp_linear (homogeneousComponent_isHomogeneous k P) (toScaledCoord (g := g) (M := M))
        refine (hQHomog x).trans (hP k Q hQ fun τ hτ => (hQHomog _).symm.trans ?_)
        show eval (toScaledCoord (thetaConstantAtLevel M τ)) _ = 0
        rw [rescale_theta_eq_constant]
        exact eval_homogeneous_component_eq_zero P _ (fun s => hHomogeneous _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (frame_set_iff_map T).1 (mem_halfCharacteristicSets.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • thetaConstantAtLevel M τ := rescale_injective (by rw [map_smul, rescale_theta_eq_constant]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [card_frame_set_eq (mem_halfCharacteristicSets.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, hKappaEq⟩ := (orthogonal_iff_proportional_thetaConstant τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, hKappaEq⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (orthogonal_iff_proportional_thetaConstant _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', hNeZero, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (hNeZero 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := even_level_theta_class_nonvanishing ThetaNonvanishing3.theta_values_not_all_zero g M τ c hM d2 hτ
    have k1_2 := e1 0 c'
    have k2 := e2 0 c
    rw [mulVec_zero] at k1_2 k2
    have hLower8 : κ * thetaConstant M τ c' = h 0 * ε c' * thetaConstant M τ c' := by
      rw [← e] at k1_2
      exact (congrFun hKappaEq c').symm.trans k1_2
    have hEpsEq : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn hLower8, mul_div_cancel_left₀ _ (h0 0)]
    rw [hEpsEq] at k2
    exact k2
  · intro γ hγ
    obtain ⟨τ, hτ, hTauEq⟩ := exists_siegel_point_stabilizer_pm_one g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (act2 γ.1 τ) hτ (symplectic_action_well_defined2 g _ _ γ.2 hτ).2
      ((orthogonal_iff_proportional_thetaConstant _ _).1 (theta_related_of_mem_level hγ τ hτ))
    let d : SubFamily g := ⟨δ, hδ⟩
    have hM' := siegel_action_properties2 g
    have hfix : siegelAction (d⁻¹ * γ).1 τ = τ := by
      rw [show siegelAction (d⁻¹ * γ).1 τ = siegelAction d⁻¹.1 (act2 γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show siegelAction (d⁻¹ * d).1 τ = siegelAction d⁻¹.1 (siegelAction δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact identity_acts_trivially g τ
    have hGammaEq : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases hTauEq _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [hGammaEq, h1, mul_one]; exact hcg
    · right; rw [hGammaEq, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem main_statement_holds2 : ThetaBaseExistence := thetaBase_existence theta_base_exists

theorem theta_final_of_base (hA : FirstAuxIndex) : GradingEventually := grading_eventually_of_inputs theta_base_exists adapted_polynomial_basis3 hA

end Siegel2.Relations2
