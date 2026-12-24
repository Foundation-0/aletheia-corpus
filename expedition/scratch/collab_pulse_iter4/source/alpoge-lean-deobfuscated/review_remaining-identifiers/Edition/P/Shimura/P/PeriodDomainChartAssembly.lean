/- Reading edition
Collects identities for adjoint matrices and eigenvector conditions, then assembles base
point data and the domain parametrisation into an analytic convex chart for the period
domain.
-/

import P.Shimura.A.AnalyticUniformizationOfPeriodDomain

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.S.ChartAmalgamation
open Matrix Complex PureShimura2 PureShimura2.L Set Topology
variable {n d : ℕ} {D : ActionCompatibilityData n} {ξ ν μ μ₀ : Vec2 n ℂ} {X : Matrix (Fin d) (Fin n) ℂ}

theorem bracket_self (x : Vec2 n ℂ) : ad D.L ℂ x *ᵥ x = 0 := by linear_combination (norm := module) (2⁻¹ : ℂ) • ad_mul_vec_antisymm (L := D.L) x x
theorem mul_neg_eigenproj_eq_self {M : SquareMatrix n ℂ} (h : X * M = -X) : X * negProj M = X := by
  rw [negProj, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.neg_mul, h]; module
theorem mul_vec_add_eq_zero_of_shift (h : X * ad D.L ℂ μ = -X) (t : AdFixesOffset D μ₀ ξ μ) : X *ᵥ (μ₀ + ξ) = 0 := by
  have a := congrArg (X *ᵥ ·) t
  have b := congrArg (X *ᵥ ·) (bracket_self (D := D) μ)
  simp only [mulVec_mulVec, h, neg_mulVec, mulVec_zero, mulVec_sub X] at a b
  linear_combination (norm := module) (2⁻¹ : ℂ) • a - b
theorem mul_ad_eq_zero_of_opposite_eigenvalues (c : μ ∈ periodPoints2 D) (h : X * ad D.L ℂ μ = -X) (e : ad D.L ℂ μ *ᵥ ν = ν) : X * ad D.L ℂ ν = 0 := by
  rw [← mul_neg_eigenproj_eq_self h, Matrix.mul_assoc, neg_eigenproj_mul_ad_eq_zero (ad_mul_ad_mul_ad_eq_ad_of_mem_periods c) e, Matrix.mul_zero]
theorem change_support_weight_bound (c₀ : μ₀ ∈ periodPoints2 D) (c : μ ∈ periodPoints2 D) (e : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (t : AdFixesOffset D μ₀ ξ μ) :
    X * ad D.L ℂ μ = -X ↔ X * e2 D ξ * ad D.L ℂ μ₀ = -(X * e2 D ξ) := by
  obtain ⟨a, b⟩ := e2_aut_and_inverse_of_ad_cube_zero (ad_neg_eigen_nilpotent (ad_mul_ad_mul_ad_eq_ad_of_mem_periods c₀) e).2
  have m : e2 D ξ *ᵥ μ₀ = μ₀ + ξ := by
    simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mul_vec_antisymm ξ μ₀, e, neg_neg, bracket_self, smul_zero, add_zero]
  have s : ad D.L ℂ μ = ad D.L ℂ (μ₀ + ξ) + ad D.L ℂ (μ - (μ₀ + ξ)) := by rw [← ad_add, add_sub_cancel]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := mul_ad_eq_zero_of_opposite_eigenvalues c h t
    rw [s, Matrix.mul_add, this, add_zero] at h
    rw [Matrix.mul_assoc, a, m, ← Matrix.mul_assoc, h, Matrix.neg_mul]
  · obtain ⟨p, q⟩ : ∃ p, e2 D ξ *ᵥ p = μ - (μ₀ + ξ) := ⟨e2 D (-ξ) *ᵥ _, by rw [mulVec_mulVec, b, one_mulVec]⟩
    rw [AdFixesOffset, s, add_mulVec, bracket_self, add_zero, ← q, ← m, ← a.monoElt] at t
    have := mul_ad_eq_zero_of_opposite_eigenvalues c₀ h (mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ b) t)
    rw [s, ← q, ← m, a.ad_mulVec_eq_conj b, a.ad_mulVec_eq_conj b, Matrix.mul_add]
    simp only [← Matrix.mul_assoc]
    rw [h, this, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_assoc, b, Matrix.mul_one]
theorem exists_factorization_of_projection {P : SquareMatrix n ℂ} {K : Submodule ℂ (Vec2 n ℂ)} (r : Module.finrank ℂ K = d) (h : ∀ v, P *ᵥ v ∈ K) (k : ∀ v ∈ K, P *ᵥ v = v) :
    ∃ (A : Matrix (Fin n) (Fin d) ℂ) (Y : Matrix (Fin d) (Fin n) ℂ), A * Y = P ∧ Y * A = 1 :=
  let ε := LinearEquiv.ofFinrankEq K (Vec2 d ℂ) (r.trans (Module.finrank_fin_fun ℂ).symm)
  ⟨LinearMap.toMatrix' (K.subtype ∘ₗ ε.symm.toLinearMap), LinearMap.toMatrix' (ε.toLinearMap ∘ₗ P.mulVecLin.codRestrict K h),
    matrix_ext_of_mul_vec fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact congrArg Subtype.val (ε.symm_apply_apply _), matrix_ext_of_mul_vec fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
      exact (congrArg ε (Subtype.ext (k _ (ε.symm v).2))).trans (ε.apply_symm_apply v)⟩
theorem hAnalytic2 (x) : AnalyticAt ℝ X.mulVec x := ((LinearMap.toContinuousLinearMap X.mulVecLin).analyticAt x).restrictScalars
theorem transpose_mul_transpose_eq_neg_iff {M : SquareMatrix n ℂ} : Mᵀ * Xᵀ = -Xᵀ ↔ X * M = -X := by rw [← transpose_mul, ← transpose_neg, transpose_inj]
theorem exists_translated_period_parametrization (h : μ₀ ∈ periodPoints2 D) : ∃ g g' y₀, IsHodgeGenerator D y₀ ∧ harm D.L g ∧ g * g' = 1 ∧ μ₀ = g *ᵥ m₀ D y₀ ∧
    g.mulVec '' {μ | ∃ y ∈ tailComplementSum D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = periodPoint D y v s} = hermitianDomain2 D μ₀ := by
  obtain ⟨y, v, s, h, hYSpec, hs, e⟩ := h
  obtain rfl : μ₀ = periodPoint D y v s := e
  obtain ⟨a, b, c⟩ := liftPair_eq_e2_product_mulVec (y := y) hYSpec hs
  refine ⟨_, _, y, h, a, b, c, Subset.antisymm ?_ fun μ q => ⟨(e2 D (-permutationTags v) * e2 D (-s)) *ᵥ μ, (mem_hermitian_domain_iff_exists_period h hYSpec hs).1 ?_, by rw [mulVec_mulVec, b, one_mulVec]⟩⟩
  · rintro _ ⟨μ, q, rfl⟩
    rw [← mulVec_mulVec, e2_grade_two_eq_one_add_ad hs, ← complexify_expTrunc]
    exact one_add_ad_preserves_hermitian_domain h hYSpec hs hs (isAut_mulVec_mem_domain (isAut_expTrunc_grade_one h hYSpec hs hYSpec) ((mem_hermitian_domain_iff_exists_period h hYSpec hs).2 q))
  · rw [← mulVec_mulVec, e2_grade_two_eq_one_add_ad ((G D ℂ 2).neg_mem hs), ← complexify_neg2, ← complexify_expTrunc]
    exact isAut_mulVec_mem_domain (isAut_expTrunc_grade_one h hYSpec hs ((G D ℝ 1).neg_mem hYSpec)) (one_add_ad_preserves_hermitian_domain h hYSpec hs ((G D ℂ 2).neg_mem hs) q)

theorem convex_frame_parametrization : convexFrameParametrization := fun n D μ₀ h₀ => by
  have c₀ := ad_mul_ad_mul_ad_eq_ad_of_mem_periods h₀
  obtain ⟨g, g', y₀, hy, a, b, e₀, hExpansion17⟩ := exists_translated_period_parametrization h₀
  have b' := mul_eq_one_comm.1 b
  obtain ⟨O, Ψ, hOneLeI, hThreeLe, hOneLeCo, hKMulCo, hCubicLe⟩ := exists_convex_analytic_chart_of_hodge_generator n D y₀ hy
  have p1 : ad D.L ℂ μ₀ * negProj (ad D.L ℂ μ₀) = -negProj (ad D.L ℂ μ₀) := by rw [negProj, mul_smul_comm, mul_sub, ← mul_assoc, c₀, ← smul_neg, neg_sub]
  have p2 : negProj (ad D.L ℂ μ₀) * ad D.L ℂ μ₀ = -negProj (ad D.L ℂ μ₀) := by rw [negProj, smul_mul_assoc, sub_mul, c₀, ← smul_neg, neg_sub]
  have hProjFix : ∀ v, ad D.L ℂ μ₀ *ᵥ v = -v → negProj (ad D.L ℂ μ₀) *ᵥ v = v := fun v e => by
    rw [negProj, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
  obtain ⟨A, Y, e1, hFactor⟩ := exists_factorization_of_projection (P := negProj (ad D.L ℂ μ₀)) (K := LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (d := complexDimension2 D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
    (fun v => by rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, add_mul, p1, one_mul, neg_add_cancel, zero_mulVec])
    fun v q => hProjFix v (eq_neg_of_add_eq_zero_left (by simpa [add_mulVec] using q))
  have hProjA : negProj (ad D.L ℂ μ₀) * A = A := by rw [← e1, Matrix.mul_assoc, hFactor, Matrix.mul_one]
  have hYProj : Y * negProj (ad D.L ℂ μ₀) = Y := by rw [← e1, ← Matrix.mul_assoc, hFactor, Matrix.one_mul]
  have hAdA : ad D.L ℂ μ₀ * A = -A := by rw [← hProjA, ← Matrix.mul_assoc, p1, Matrix.neg_mul]
  have hYAd : Y * ad D.L ℂ μ₀ = -Y := by rw [← hYProj, Matrix.mul_assoc, p2, Matrix.mul_neg]
  have hAdAVec : ∀ w, ad D.L ℂ μ₀ *ᵥ A *ᵥ w = -(A *ᵥ w) := fun w => by rw [mulVec_mulVec, hAdA, neg_mulVec]
  have hComp := fun w => (e2_aut_and_inverse_of_ad_cube_zero (ad_neg_eigen_nilpotent c₀ (hAdAVec w)).2).2
  have mp : ∀ w, g' *ᵥ A *ᵥ w ∈ O → g *ᵥ Ψ (g' *ᵥ A *ᵥ w) ∈ hermitianDomain2 D μ₀ := fun w q => hExpansion17.le ⟨_, hCubicLe.le ⟨_, q, rfl⟩, rfl⟩
  have tr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → AdFixesOffset D μ₀ (A *ᵥ w) (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) := fun w q => by
    have := (hKMulCo _ q).2.2.2.map a
    rwa [← e₀, mulVec_mulVec _ g g', b, one_mulVec] at this
  have hConn := fun w q X => change_support_weight_bound (X := X) (d := complexDimension2 D μ₀) h₀ (connectedComponentIn_subset _ _ (mp w q)) (hAdAVec w) (tr w q)
  have sj : ∀ μ ∈ hermitianDomain2 D μ₀, ∃ w, g' *ᵥ A *ᵥ w ∈ O ∧ g *ᵥ Ψ (g' *ᵥ A *ᵥ w) = μ := fun μ q => by
    obtain ⟨_, ⟨ξ, m, rfl⟩, rfl⟩ := ((congrArg _ hCubicLe).trans hExpansion17).ge q
    refine ⟨Y *ᵥ g *ᵥ ξ, ?_⟩
    rw [mulVec_mulVec _ A Y, e1, hProjFix _ (by rw [e₀, ← a.monoElt, (hKMulCo ξ m).1, mulVec_neg]), mulVec_mulVec, b', one_mulVec]
    exact ⟨m, rfl⟩
  have fr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → IsAdaptedFrame2 D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) ((e2 D (-(A *ᵥ w)))ᵀ * Yᵀ :) := fun w q => by
    have k : Y * e2 D (-(A *ᵥ w)) * e2 D (A *ᵥ w) = Y := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (hComp w), Matrix.mul_one]
    rw [← transpose_mul]
    refine ⟨mp w q, (transpose_mul_transpose_eq_neg_iff (X := Y * e2 D (-(A *ᵥ w)))).2 ((hConn w q _).2 (by rw [k]; exact hYAd)),
      (rank_transpose (Y * e2 D (-(A *ᵥ w)))).trans ((rank_le_height _).antisymm ?_)⟩
    have := rank_mul_le_left (Y * e2 D (-(A *ᵥ w))) (e2 D (A *ᵥ w) * A)
    rwa [← Matrix.mul_assoc, k, hFactor, rank_one, Fintype.card_fin] at this
  have hOrbit : ∀ w w' F, g' *ᵥ A *ᵥ w ∈ O → g' *ᵥ A *ᵥ w' ∈ O → IsAdaptedFrame2 D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) F →
      IsAdaptedFrame2 D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w')) F → w = w' := fun w w' F q q' f f' => by
    have r := (rank_transpose (of F)).trans f.2.2
    replace f := (transpose_mul_transpose_eq_neg_iff (X := (of F)ᵀ)).1 f.2.1
    replace f' := (transpose_mul_transpose_eq_neg_iff (X := (of F)ᵀ)).1 f'.2.1
    generalize (of F)ᵀ = X at f f' r
    have z : ad D.L ℂ (A *ᵥ w) * A = 0 := by
      have := congrArg (· * A) (ad_neg_eigen_nilpotent c₀ (hAdAVec w)).1
      simpa only [Matrix.mul_assoc, hProjA, Matrix.zero_mul] using this
    have k := mul_neg_eigenproj_eq_self ((hConn w q X).1 f)
    rw [← e1, ← Matrix.mul_assoc, Matrix.mul_assoc X, show e2 D (A *ᵥ w) * A = A by
      simp [e2, Matrix.add_mul, pow_two, Matrix.mul_assoc, z]] at k
    refine mulVec_injective_of_isUnit (A := X * A) (mulVec_surjective_iff_isUnit.1 fun u => ?_) ?_
    · obtain ⟨x, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range X.mulVecLin) (r.trans (by simp))).ge (x := u) trivial
      exact ⟨Y *ᵥ e2 D (-(A *ᵥ w)) *ᵥ x, by
        rw [mulVec_mulVec, k, mulVec_mulVec, Matrix.mul_assoc, hComp, Matrix.mul_one, mulVecLin_apply]⟩
    · have := (mul_vec_add_eq_zero_of_shift f (tr w q)).trans (mul_vec_add_eq_zero_of_shift f' (tr w' q')).symm
      rwa [mulVec_add, mulVec_add, add_right_inj, mulVec_mulVec, mulVec_mulVec] at this
  have al : ∀ w, AnalyticAt ℝ (fun w => g' *ᵥ A *ᵥ w) w := fun w => (hAnalytic2 _).comp (hAnalytic2 w)
  refine ⟨Yᵀ, A, {w | g' *ᵥ A *ᵥ w ∈ O}, fun w => g *ᵥ Ψ (g' *ᵥ A *ᵥ w), isOpen_iff_mem_nhds.2 fun w q =>
    ((al w).continuousAt.tendsto.eventually (hKMulCo _ q).2.1).mono fun w k => k ?_,
    hOneLeI.linear_preimage ((g'.mulVecLin ∘ₗ A.mulVecLin).restrictScalars ℝ), ⟨mp, fun w q w' q' e => hOrbit w w' _ q q' (fr w q)
      ((congrArg (IsAdaptedFrame2 D μ₀ · _) e).mp (fr w q)), sj⟩, fun w q => (hAnalytic2 _).comp ((hKMulCo _ q).2.2.1.comp (f := fun w => g' *ᵥ A *ᵥ w) (al w)),
    by simp only [mulVec_zero, hOneLeCo, ← e₀], hAdA, by rw [← transpose_mul, hFactor, transpose_one], fr, fun μ μ' F f f' => ?_⟩
  · rw [show m₀ D y₀ = g' *ᵥ μ₀ by rw [e₀, mulVec_mulVec, b', one_mulVec], ← (a.inv2 b).monoElt, hAdAVec, mulVec_neg]
  · obtain ⟨w, q, rfl⟩ := sj μ f.1
    obtain ⟨w', q', rfl⟩ := sj μ' f'.1
    rw [hOrbit w w' F q q' f f']

end MixedShimura3.S.ChartAmalgamation
