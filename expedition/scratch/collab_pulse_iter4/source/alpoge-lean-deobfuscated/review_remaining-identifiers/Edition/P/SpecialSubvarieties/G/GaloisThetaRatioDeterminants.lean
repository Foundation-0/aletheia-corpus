/- Reading edition
Shows that kernel vectors give block-form tensors and computes the determinant of a
composite linear map as a power of one determinant times a period determinant, feeding the
Galois theta-ratio statement.
-/

import P.SpecialSubvarieties.T.ThetaDataAxiomsAndReductions
import P.SpecialSubvarieties.S.SiegelPeriodTransferIdentities
import P.Shimura.A.AssemblyOfPeriodFrameResults

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S MixedShimura3.PeriodFrames MixedDatum
open Siegel2 (MatrixFamily CoordinateFamily periodGraphQuotient)
open MixedShimura2 (scaledBoxBudget local_rules toSubmodule2 LieBlockAlgebraStatement)
section
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ x : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
theorem exists_decomp3 (a : OptimalSubvarietyInputs) (o : jNumeratorPoly2 D ℂ *ᵥ x = 0) : ∃ S, complexRho e x = toSubmodule2 0 0 (flattenMatrix e x) S := by
  obtain ⟨v, S, h⟩ := complex_rho_grade_one_blocks e a.l.hML2 (proj_one_mul_vec_mem_grade_one x)
  obtain ⟨S', h'⟩ := complex_rho_grade_two_blocks e a.l.hML2 (rho_inv_mul_rho x)
  have : complexRho e x = toSubmodule2 0 0 v (S + S') := by
    conv_lhs => rw [← exists_scaled_trace_projection (D := D) x, o, zero_add, map_add, h, h', lie_block_add _ _ _ _ a.l.hML2]
    simp
  exact ⟨_, flatten_eq_of_block_eq e this ▸ this⟩
theorem det_composite_eq_pow_mul {q d : ℕ} (ε : Fin r → Fin q) (M : LieBlockAlgebraStatement) {lam : CoordinateFamily (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
    {fiberTranslationCentralizer : Vec2 g ℂ →ₗ[ℂ] Fin q → Vec2 n ℂ} (hm : ∀ b, (∀ t, fiberTranslationCentralizer b t ∈ G D ℂ 1) ∧
      blockColumnSumMap e ε (fiberTranslationCentralizer b) = fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : CoordinateFamily (g + r)) {Γ : SquareMatrix n ℂ} {δ : SquareMatrix B.D.n ℂ} {γ : MatrixFamily g ℂ} (ha : hqMem3 ℂ e.α * Γ = δ * hqMem3 ℂ e.α)
    (hr : ∀ x ∈ G D ℂ 1, ∃ S, complexRho e (Γ *ᵥ x) = toSubmodule2 0 0 (γ * flattenMatrix e x) S) (h2 : ∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) :
    LinearMap.det (hNLeMul3 e ε lam (K * hqMem3 ℂ e.α) T ∘ₗ liftToGenericFiber q Γ ∘ₗ complexParameters C₁ fiberTranslationCentralizer) =
      (K * δ * (hqMem3 ℂ e.α * C₁)).det ^ q * (periodGraphQuotient (MixedShimura2.tau2 T) * γ * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g)).det := by
  rw [det_lower_block_triangular _ (liftToGenericFiber q (K * δ * (hqMem3 ℂ e.α * C₁))), det_pointwise_mulVec, det_lower_block_triangular _ (toLin' (periodGraphQuotient (MixedShimura2.tau2 T) * γ * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (Vec2 g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (fiberTranslationCentralizer 0 t + c t)))) = c t
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, h2 _ (c t).2, hl]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (fiberTranslationCentralizer b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S hWitness using fun t => complex_rho_grade_one_blocks e M ((hm b).1 t)
    choose S' hS using fun t => complex_rho_grade_two_blocks e M (c t).2
    choose S'' hT using fun t => hr _ ((hm b).1 t)
    rw [← mulVec_mulVec, ← (hm b).2, mulVec_column_sum_apply e ε hWitness]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, tangent_map_apply, mulVec_add, h2 _ (c _).2, map_add, hT, hS, lie_block_add _ _ _ _ M, add_zero, add_zero, add_zero, graph_eval_vector_block,
      Matrix.mul_assoc, flatten_eq_of_block_eq e (hWitness _)]
  · refine fun x y => funext fun t => ?_
    change (K * hqMem3 ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (fiberTranslationCentralizer y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, alpha_vanishes_on_positive_grade e ((hm _).1 _), alpha_vanishes_on_positive_grade e (y.2 t).2, mulVec_zero, add_zero]
end

theorem norm2 (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (idealUnit : domainAutomorphismProperties) : GaloisEquivThetaRatios := fun n D μ₀ h₀ g r B 𝔲 e => by
  obtain ⟨hML, M2, hSymmetricInput2, hMFourth2, l1, hLTwo2, hc⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨a.l.hML2, a.l.hOptimalInput, a.l.hSymmetricInput, a.l.hMFourth, a.G.f.hCoefficientNorm, a.G.f.hLTwo, x.hc⟩
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), (0 < q ∧ q ≤ r + 1) ∧ Function.Injective ε ∧
      ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, ⟨one_pos, le_rfl⟩, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, ⟨r.succ_pos, Nat.le_succ _⟩, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, c₀, c0, -, ⟨C, hC⟩, fr⟩ := x.height_condition_of_subgroup_vanishing B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := exists_alpha_right_inverse e
  obtain ⟨fiberTranslationCentralizer, hm⟩ := exists_grade_one_column_section e ε hε
  obtain ⟨lam, hl⟩ := exists_grade_two_left_inverse e hML
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (PureShimura2.complexDimension2 B.D.L B.D.y₀)) ℂ) (δ δ' : SquareMatrix B.D.n ℂ), δᵀ * killingMatrix2 B.D.L ℂ * δ = killingMatrix2 B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * killingMatrix2 B.D.L ℂ * δ * (hqMem3 ℂ e.α * (β * ((killingMatrix2 B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : killingMatrix2 B.D.L ℂ * δ = δ'ᵀ * killingMatrix2 B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (hqMem3 ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * HasLocalProductExpansion.parameterFiber B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : HasLocalProductExpansion.parameterFiber B.D B₀ y = HasLocalProductExpansion.parameterFiber B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ hermitianDomain2 D μ₀, LinearMap.det (hNLeMul3 e ε lam ((HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ).2)ᵀ * killingMatrix2 B.D.L ℂ * hqMem3 ℂ e.α) (e.σ μ).1 ∘ₗ
      complexParameters (β * ((killingMatrix2 B.D.L ℂ)⁻¹ * Cᵀ)) fiberTranslationCentralizer) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (complexParameters _ _), show LinearMap.id = liftToGenericFiber q (1 : SquareMatrix n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, det_frame_composite e ε hML hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, scaledBoxBudget]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (sigma_complex_coordinates e h).2.1, periodGraphQuotient]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : IsAdaptedFrame2 D μ₀ μ F) => det_comparison_of_same_kernel (liftToGenericFiber q (of F)ᵀ) _ _ (fun p =>
    (exists_right_inverse_of_full_row_rank (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨liftToGenericFiber q R p, funext fun t => by rw [pointwise_mulVec_apply, pointwise_mulVec_apply, mulVec_mulVec, a, one_mulVec]⟩)
    (frame_coordinates_eq_zero_iff e ε hML hl hMFourth2 l1 hc idealUnit h₀ hs f (fr _ (sigma_complex_coordinates e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  obtain ⟨κ⟩ := let ⟨_, l, _⟩ := (assemble_polynomial_frame_result a x idealUnit n D μ₀ h₀ g r B 𝔲 e _ (mem_connectedComponentIn h₀)).2; (A _ _ l).1
  obtain ⟨s, ev⟩ := right_base_of_compatible_forms (κ := Fin n × Fin (complexDimension2 D μ₀))
    { toFun c := liftToGenericFiber q (of fun i j => c (i, j))ᵀ ∘ₗ complexParameters (β * ((killingMatrix2 B.D.L ℂ)⁻¹ * Cᵀ)) fiberTranslationCentralizer ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, evalMatrix2 s F = LinearMap.det (liftToGenericFiber q Fᵀ ∘ₗ complexParameters (β * ((killingMatrix2 B.D.L ℂ)⁻¹ * Cᵀ)) fiberTranslationCentralizer ∘ₗ κ.toLinearMap) := fun _ => ev _
  choose c k using fun μ F f => (A μ F f).2 κ
  have h1 : ∀ μ F f, 1 = c μ F f * evalMatrix2 s (of F) := fun μ F f => ((d0 μ f.1).symm.trans (k μ F f LinearMap.id)).trans (by rw [ev]; rfl)
  have key : ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → ∀ (Γ : SquareMatrix n ℂ) (δ δ' : SquareMatrix B.D.n ℂ) (γ : MatrixFamily g ℂ), hqMem3 ℂ e.α * Γ = δ * hqMem3 ℂ e.α → δ * δ' = 1 → harm B.D.L δ →
      (∀ x ∈ G D ℂ 1, ∃ S, complexRho e (Γ *ᵥ x) = MixedShimura2.toSubmodule2 0 0 (γ * flattenMatrix e x) S) → (∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) → evalMatrix2 s (Γᵀ * of F) =
        (C * (δ' * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ).2)).det ^ q * (periodGraphQuotient (MixedShimura2.tau2 (e.σ μ).1) * γ * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g)).det * evalMatrix2 s (of F) :=
    fun μ F f Γ δ δ' γ ha i hδ hr h2 => by
      have h2 := (det_composite_eq_pow_mul e ε hML hl hm _ _ _ ha hr h2).symm.trans (k μ F f (liftToGenericFiber q Γ))
      rw [← LinearMap.comp_assoc, ← lift_mul_eq_comp, ← transpose_transpose Γ, ← transpose_mul, ← ev, top _ _ _ (hδ.killingMatrix2 i) i] at h2
      exact (fun (a b c X : ℂ) (u : 1 = c * a) (v : X = c * b) => show b = X * a by linear_combination b * u - a * v) _ _ _ _ (h1 μ F f) h2
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, lift_mul_eq_comp, LinearMap.comp_assoc, LinearMap.det_comp, det_pointwise_mulVec, det_transpose],
    fun μ F f z => by simpa [z] using h1 μ F f, fun μ F f => ?_, fun μ F f t m => ?_, fun μ F f => ?_⟩
  · rintro γ β' δ hDeltaProp hδ ha hr μ' h' (rfl : μ = hgZero2 ℂ γ *ᵥ μ')
    replace h1 := h1 _ F f
    replace k := k _ F f
    generalize c _ F f = c at h1 k
    obtain ⟨witness, ha, γ₀, b₀, hr, h4⟩ := sigma_equivariant e M2 hSymmetricInput2 hMFourth2 hLTwo2 hDeltaProp hδ ha hr h'
    have h2 := (det_frame_composite e ε hML hl hm _ _ _ ha hr).symm.trans (k (liftToGenericFiber q (hgZero2 ℂ γ)))
    rw [← LinearMap.comp_assoc, ← lift_mul_eq_comp, ← transpose_transpose (hgZero2 ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
      top _ _ _ (cast_matrix_preserves_killing hδ) (cast_integral_matrix_inv_products δ).1, witness] at h2
    have my := (sigma_complex_coordinates e h').2.1
    have hMemX5 : act2 δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
    obtain ⟨-, u, -, b, du⟩ := (fr _ hMemX5).2.2.2.2.2 (hgZero2 ℂ δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2 :) ⟨hMemX5, by
      change (ad B.D.L ℝ (act2 δ (e.σ μ').2)).map ofReal * (hgZero2 ℂ δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2) = I • (hgZero2 ℂ δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2)
      rw [← ad_complexify, complex_cast_arithmetic_action, ← Matrix.mul_assoc, ← cast_matrix_intertwines_ad hδ, Matrix.mul_assoc, ad_complexify, ← Matrix.mul_smul]
      exact congrArg _ (fr _ my).1.2.1,
      (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (cast_integral_matrix_inv_products δ).1)).trans (fr _ my).1.2.2⟩
    replace b : hgZero2 ℂ δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2 = HasLocalProductExpansion.parameterFiber B.D B₀ (act2 δ (e.σ μ').2) * u := b
    have h3 : (C * (hgZero2 ℂ δ⁻¹ * HasLocalProductExpansion.parameterFiber B.D B₀ (act2 δ (e.σ μ').2))).det * B.D.idx5 (hgZero2 ℂ δ) (e.σ μ').2 = 1 := by
      rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (hgZero2 ℂ δ⁻¹), (cast_integral_matrix_inv_products δ).2,
        Matrix.one_mul, d1 _ my]
    have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
      fun s s' c X j m t h1 h2 h3 h4 => by
        have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
        linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
    exact ⟨witness, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
  · rw [key μ F f _ 1 1 1 (by rw [Matrix.mul_add, alpha_intertwines_ad, alpha_vanishes_on_positive_grade e (k := 1) m, ad_zero]; simp) (one_mul _) (fun _ => by simp)
      (fun x u => by rw [add_mulVec, one_mulVec, ad_grade_two_one_eq_zero m u, add_zero, Matrix.one_mul]; exact exists_decomp3 e a (projections_of_mem_grade_one u).1)
      (fun x u => by rw [add_mulVec, one_mulVec, ad_grade_two_two_eq_zero m u, add_zero]), Matrix.one_mul, d1 _ (sigma_complex_coordinates e f.1).2.1, periodGraphQuotient]
    simp [fromCols_mul_fromRows]
  rintro A h μ' h' (rfl : μ = local_rules A *ᵥ μ')
  obtain ⟨δ, δ', ha, i, hδ, re⟩ := exists_conjugating_matrix e h₀ h
  obtain ⟨γ, g1, g2, hGammaProp⟩ := indicatorWeight e a (exists_decomp3 e a) h₀ h
  have my := (sigma_complex_coordinates e h').2.1
  have hMemX5 := (sigma_complex_coordinates e f.1).2.1
  have hThetaEq : permutationTags (e.σ (local_rules A *ᵥ μ')).2 = δ *ᵥ permutationTags (e.σ μ').2 := by
    rw [((e.pt _ _).1 ⟨f.1, rfl⟩).2.1, ((e.pt _ _).1 ⟨h', rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (I • · *ᵥ μ') ha
  have m := norm_det_sq_mul_im_det l1 (τ := MixedShimura2.tau2 (e.σ (local_rules A *ᵥ μ')).1) (τ' := MixedShimura2.tau2 (e.σ μ').1) (sigma_complex_coordinates e f.1).1.2 (sigma_complex_coordinates e h').1.2 g1 (hGammaProp _ h')
  erw [key _ F f (local_rules A) δ δ' (local_rules γ) ha i hδ (fun x u => g2 x (projections_of_mem_grade_one u).1 ▸ exists_decomp3 e a (hiBound3 h₀ h (projections_of_mem_grade_one u).1)) fun _ => S.hFixC h.2.2.1]
  generalize (e.σ (local_rules A *ᵥ μ')) = z at *
  obtain ⟨-, u, -, b, -⟩ := (fr _ hMemX5).2.2.2.2.2 (δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2 :) ⟨hMemX5, by
    change (ad B.D.L ℝ z.2).map ofReal * (δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2) = I • (δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2)
    rw [← ad_complexify, hThetaEq, ← Matrix.mul_assoc, ← hδ, Matrix.mul_assoc, ad_complexify, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)).trans (fr _ my).1.2.2⟩
  replace b : δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2 = HasLocalProductExpansion.parameterFiber B.D B₀ z.2 * u := b
  have h3 : ‖(C * (δ' * HasLocalProductExpansion.parameterFiber B.D B₀ z.2)).det‖ * ‖u.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc δ', mul_eq_one_comm.1 i,
      Matrix.one_mul, d1 _ my, norm_one]
  have h4 : EntrywiseAnalyticAt.blockMinGram B.D (e.σ μ').2 = ‖u.det‖ ^ 2 * EntrywiseAnalyticAt.blockMinGram B.D z.2 := mul_left_cancel₀ c0.ne' (by
    rw [mul_left_comm, ← (fr _ my).2.2.2.1, ← (fr _ hMemX5).2.2.2.1]
    conv_lhs => rw [← hδ.killingMatrix2 i]
    rw [← re, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc _ δ, b, conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, det_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
    ring)
  rw [h4, hDependsY, hDependsY, ← m, norm_mul, norm_mul, norm_pow]
  exact (fun (X m S Y U γ : ℝ) (h : (X * U) ^ (2 * q) = 1) => show (X ^ q * m * S) ^ 2 * (Y * (U ^ 2 * γ) ^ q) = S ^ 2 * (m ^ 2 * Y * γ ^ q) by
    linear_combination (m ^ 2 * S ^ 2 * Y * γ ^ q) * h) _ _ _ _ _ _ (by rw [h3, one_pow])
end ShimuraComponentBounds.IsProductDecomp
