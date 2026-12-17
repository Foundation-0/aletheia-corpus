/- Reading edition
Characterizes the coefficient space as holomorphic functions with automorphy, proves
eventual polynomial bounds on Siegel sets from directional bounds, and derives a division
statement for modular forms.
-/

import P.PureShimura.U.UnipotentCoordinateDirections
import P.PureShimura.S.SlashOperatorProperties
import P.PureShimura.A.AdaptedProfileSchemeProof
import P.PureShimura.L.LojasiewiczHeightComparisons
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
open Matrix Complex Filter Topology PureShimura2.EntrywiseAnalyticAt.P
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance certificateBoxes blockMinGram)
open PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
open W (isIrreducibleDatum IsTrivialOn realSquareMatrix)
variable {D : Datum2}

theorem mem_coefficientSpace_iff2 {Γ : Subgroup (IntGL D.n)} {k : ℕ} {f : Vec2 D.n ℝ → ℂ} : coefficientSpace D Γ 1 k f ↔ f ∈ D.polynomialGrowthFunctions ∧
    ∀ γ ∈ Γ, ∀ y ∈ D.X, f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y := by
  have : IsTrivialOn D (realSquareMatrix 1) = D.X := Set.sep_eq_self_iff_mem_true.2 fun y _ => (congrArg (· *ᵥ y) L.realMatrix_one).trans (one_mulVec y)
  simp only [coefficientSpace, AsympMonotone, this, mul_one, one_mul, forall_const]
  rfl
theorem eventually_poly_bound_on_siegel_set (cn : ProjectiveThetaImageInvariance) (a : D.NilpotentConeData) {ψ : Vec2 D.n ℝ → ℂ} {k : ℕ} {S : ℝ} (h : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.coordVal fun j => I * t j)‖ ≤ S) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ D.X, ∀ γ, IsAut2 D.L D.y₀ γ → act2 γ y ∈ a.set →
      ‖ψ (act2 γ y)‖ ≤ n * (1 + ‖y‖) ^ n := by
  obtain ⟨B, b, hbBound, hB⟩ := EntrywiseAnalyticAt.Y.exists_polynomial_bound_e2 a cn
  obtain ⟨C₁, C1, h1⟩ := Z.Lower.vertexProduct a
  obtain ⟨C₂, h2⟩ := Z.Lattice5.rankStructure cn D a
  filter_upwards [eventually_ge_atTop (b * k), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (S * (B * (1 + C₁ + C₁ * |C₂|) ^ b) ^ k)] with n n1 hBound68 y hy γ g m
  have l := (h2 y hy γ g m).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  obtain ⟨t, t0, x, hx, tr⟩ := m
  have a1 := EntrywiseAnalyticAt.Y.isAutomorphism_e2_shift L.domain_automorphism_properties3 a fun j => I * t j
  have v := h x hx t t0
  have S0 := (norm_nonneg _).trans v
  rw [val, EntrywiseAnalyticAt.Y.chosenPoint_eq L.domain_automorphism_properties3 (a.hCompact2.2 hx) a1 tr, norm_div, norm_pow,
    div_le_iff₀ (pow_pos (norm_pos_iff.2 ((cn D).1 _ a1 x (a.hCompact2.2 hx) _ tr).1) k)] at v
  have z : ‖fun j => I * t j‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real]; exact norm_le_pi_norm t j
  have z' : 1 + ‖fun j => I * t j‖ ≤ (1 + C₁ + C₁ * |C₂|) * (1 + ‖y‖) := by
    linarith [(h1 t t0 x hx _ tr).1, mul_le_mul_of_nonneg_left l C1.le, norm_nonneg y, mul_nonneg C1.le (norm_nonneg y)]
  refine (v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ x (a.hCompact2.2 hx)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) z' b) hbBound)) k) S0)).trans ?_
  rw [mul_pow _ (1 + ‖y‖), ← mul_assoc, mul_pow _ (_ ^ b), ← pow_mul, ← mul_assoc]
  exact mul_le_mul hBound68 (pow_le_pow_right₀ (one_le_one_add_norm3 y) n1) (by positivity) n.cast_nonneg

theorem modular_form_division_statement (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (bound_of_adapted_basis_and_cusp : H.FiniteSiegelCellCover) : holomorphicQuotientIsModular := fun D Γ Y k k' f g φ s b lv hf hg n0 hφ e => by
  rw [mem_coefficientSpace_iff2] at hf hg ⊢
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have hLevelProps := (automorphic_forms_closure_holds cn height_bound_of_offdiag L.canonical_heights_holds3 D).2.2
  have hGammaAut : ∀ {γ}, γ ∈ Γ → IsAut2 D.L D.y₀ γ := fun h => isAut_of_mem_congruence (lv.1 h)
  have hCertMul : ∀ {γ}, IsAut2 D.L D.y₀ γ → ∀ y ∈ D.X, certificateBoxes D γ (k + k') f y = certificateBoxes D γ k φ y * certificateBoxes D γ k' g y := fun a y hy => by
    rw [certificateBoxes, certificateBoxes, certificateBoxes, e _ (arithmeticAction_mem_of_terms a hy), pow_add, mul_div_mul_comm]
  have l : ∀ γ ∈ Γ, ∀ y ∈ D.X, φ (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * φ y := fun γ m y hy => (slash_eq_self_iff_invariant cn (hGammaAut m) hy).1
    (eq_zero_of_eventually_zero_convex c (holomorphic_certificateBoxes cn c (hGammaAut m) hφ) hφ hg.1.1 (fun y hy => by
      rw [← e y hy, ← (slash_eq_self_iff_invariant cn (hGammaAut m) hy).2 (hf.2 γ m y hy), hCertMul (hGammaAut m) y hy, (slash_eq_self_iff_invariant cn (hGammaAut m) hy).2 (hg.2 γ m y hy)]) n0 y hy)
  refine ⟨⟨hφ, ?_⟩, l⟩
  have hCertInvariant : ∀ u w, (∀ γ ∈ Γ, ∀ y ∈ D.X, u (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ w * u y) → ∀ δ ∈ D.level2 3, ModularTransformationLaw (certificateBoxes D δ w u) w Y.factorial :=
    fun u w h δ d γ m y hy => by
      have p := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd lv.2.1.ne' (mul_mem (mul_mem d m) (inv_mem d)) fun m m0 m1 =>
        Nat.dvd_factorial m0 (m1.trans lv.2.2)).1
      rw [action_compat_update cn (isAut_of_mem_congruence (pow_mem m _)) hy, ← compatible_weights_of_flow_estimates cn (hGammaAut p) (isAut_of_mem_congruence d) (h _ p) hy, conj_pow, inv_mul_cancel_right]
  obtain ⟨𝒞, fin, hCosetCover, hCastVal⟩ := bound_of_adapted_basis_and_cusp D
  have : Finite (D.level2 3 ⧸ Γ.subgroupOf (D.level2 3)) := Nat.finite_of_card_ne_zero lv.2.1.ne'
  obtain ⟨n, hn⟩ := (eventually_all.2 fun q : D.level2 3 ⧸ Γ.subgroupOf (D.level2 3) => (eventually_all_finite fin).2 fun a ha => by
    have d := (q.out⁻¹).2
    have t := isAut_of_mem_congruence d
    obtain ⟨S, hS⟩ := exists_uniform_bound8 a cn c Y.factorial_pos (holomorphic_certificateBoxes cn c t hφ) ((hLevelProps _ _ f t).1 hf.1) ((hLevelProps _ _ g t).1 hg.1) (hCertInvariant φ k l _ d)
      (hCertInvariant f _ hf.2 _ d) (hCertInvariant g _ hg.2 _ d) (hCertMul t) (by
        obtain ⟨y, hy, n⟩ := n0
        obtain ⟨x, hx, rfl⟩ := t.2.ge hy
        exact ⟨x, hx, div_ne_zero n (pow_ne_zero _ (finite_coord_valuations_below_one cn t hx).1)⟩) s b (hCosetCover a ha)
    exact eventually_poly_bound_on_siegel_set cn a hS : ∀ᶠ n : ℕ in atTop, ∀ q : D.level2 3 ⧸ Γ.subgroupOf (D.level2 3), ∀ a ∈ 𝒞, ∀ y ∈ D.X, ∀ γ, IsAut2 D.L D.y₀ γ →
      act2 γ y ∈ a.set → ‖certificateBoxes D (q.out⁻¹ : D.level2 3) k φ (act2 γ y)‖ ≤ n * (1 + ‖y‖) ^ n).exists
  obtain ⟨C, r, C0, hC⟩ := automorphy_factor_poly_lower_bound (D := D) cn
  refine ⟨C ^ k * n, r * k + n, fun y hy => ?_⟩
  obtain ⟨γ, m, a, ha, p⟩ := hCastVal y hy
  obtain ⟨h, hOutEqMul⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.level2 3)) ⟨γ, m⟩
  have v := hn (QuotientGroup.mk ⟨γ, m⟩) a ha y hy γ (isAut_of_mem_congruence m) p
  have hi : (((⟨γ, m⟩ * h.1)⁻¹ : D.level2 3) : IntGL D.n) * γ ∈ Γ := by
    rw [Subgroup.coe_inv, Subgroup.coe_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem h.2
  rw [hOutEqMul, action_compat_update cn (isAut_of_mem_congruence m) hy, (slash_eq_self_iff_invariant cn (hGammaAut hi) hy).2 (l _ hi y hy), norm_mul, norm_pow] at v
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := k) (hC γ (isAut_of_mem_congruence m) y hy))).trans ?_
  rw [mul_pow, mul_assoc, pow_add, mul_mul_mul_comm, pow_mul, ← mul_pow C]
  exact mul_le_mul_of_nonneg_left v (by positivity)

end PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
