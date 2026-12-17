/- Reading edition
Combines auxiliary hypotheses on Galois actions, theta coordinates and level structure to
show various uniformity statements hold with constants bounded by an explicit function of
the given parameters.
-/

import P.SpecialPoints.U.UniformConstantSchedule

set_option autoImplicit false
open PureShimuraBounds2.UniformConstantBounds (ExistsAckBounded hPos13 add_le_pow_add_succ2 mul_le_pow_add9 pow_le_pow_mul7 le_add_two_pow_one le_add_two_pow_self)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds2.ScaleAtLeast65536 R₀)

section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.R
open Matrix Siegel2
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem constant_bound_of_reduction_condition {κ : Type} [Fintype κ] [DecidableEq κ] {c C : ℝ} (H : PureShimuraBounds2.UniformConstantBounds.reductionConstantCondition κ c C) : PureShimuraBounds2.UniformConstantBounds.reductionConst κ c C := by
  intro Q A P P' χ ν e w d s h0 t
  have e1 : intMatrixToReal2 P * intMatrixToReal2 P' = 1 := by rw [← intCastMatrix_mul, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, intMatrixToReal2 P * (intMatrixToReal2 P' * X) = X := fun X => by rw [← mul_assoc, e1, one_mul]
  have e3 : ∀ X, (intMatrixToReal2 P')ᵀ * ((intMatrixToReal2 P)ᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e1, transpose_one, one_mul]
  have u : IsUnit ((intMatrixToReal2 P)ᵀ * Q * intMatrixToReal2 P).det := by
    have := isUnit_det_of_right_inverse e1
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (intMatrixToReal2 (P' * A * P))ᵀ * ((intMatrixToReal2 P)ᵀ * Q * intMatrixToReal2 P) = (intMatrixToReal2 P)ᵀ * Q * intMatrixToReal2 P * intMatrixToReal2 (P' * A * P) := by
    simp only [intCastMatrix_mul, transpose_mul, mul_assoc, e2, e3]
    rw [← mul_assoc _ Q, s, mul_assoc]
  refine H _ χ ν {P' * A * P} w h0 (fun _ h => ?_) _ rfl (Submodule.subset_span ⟨_, rfl, ?_⟩)
  · rw [h, s', trace_mul_comm, mul_assoc _ _ (intMatrixToReal2 (P' * A * P)), nonsing_inv_mul_cancel_left _ _ u]
    simp only [intCastMatrix_mul, mul_assoc, e2]
    rwa [trace_mul_comm, mul_assoc, mul_assoc, e1, mul_one]
  · rw [mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]
end PureShimura2.R
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel2.ThetaAndLieBounds IntermediateField
variable {g : ℕ}
open ThetaMatrixArithmetic in
theorem exists_near_integer_galois_period (routing_lower_bound : GramDeterminantBounds) (hMulLeftLe : GaloisCompositionAndLevelFourAction) (d : ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) {g M : ℕ} {c₁ : ℝ} {𝒯 : _} (hM : 0 < M) (hPullData : 4 ∣ M) (B : Base g M c₁ 𝒯)
    (a1 : NormalizedThetaGaloisAtLevel g M) : ∀ (τ : CoordinateFamily g) k σ, Support2 M k τ → Invariant2 k σ → ∃ u, GaloisCompatibleData σ τ τ u ∧ Siegel2.CongruentMod M (u M) 1 := by
  intro τ k σ hk hσ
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
  obtain ⟨κ, hKappaMem7, h⟩ := mk.val
  replace h : ∀ c, σ (thetaConstantAtLevel M τ c) = κ * thetaConstantAtLevel M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [shift_survives_zero_eq_self] at p
    rw [theta_level_eq_shifted d hk.1, theta_level_eq_shifted d mk.tgt, ← theta_rational_eq_shifted d hk.1, h M _ (by positivity) dvd_rfl, theta_rational_eq_shifted d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := ThetaMatrixArithmetic.matrix_congr_iff_exists_smul.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, reduce2, reduce2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, hTSpec3⟩ := B.ratIndicator τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 hTSpec3 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * thetaConstantAtLevel M τ c₀ / σ (thetaConstantAtLevel M τ c₀), div_ne_zero (mul_ne_zero hKappaMem7 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [valueRatio, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have hParity := (B.hLiftCongr γ hγ).imp (matrix_congr_of_dvd (hPullData.mul_left 2)) (matrix_congr_of_dvd (hPullData.mul_left 2))
  have hDvd : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (congr_iff_reduce_eq.1 (mk.action_entry_compatible M _ (by positivity) hDvd)).trans (congr_iff_reduce_eq.1 (matrix_congr_of_dvd hDvd u1))
  have m1 := (hMulLeftLe g).1 σ _ _ _ _ _ _ mk ((hMulLeftLe g).2 γ τ' mk.tgt hParity)
  obtain e | e := (B.hLiftCongr γ hγ).imp (matrix_congr_of_dvd (Dvd.intro_left 2 rfl)) (matrix_congr_of_dvd (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [congr_iff_reduce_eq, map_mul, u4, map_one, mul_one] using e⟩
  · have rho_inv_mul_rho := (hMulLeftLe g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (congr_iff_reduce_eq.2 rfl))
    rw [(routing_lower_bound g).1 (Subtype.val (⟨-1, _⟩ : SubFamily g)), show intToRat (-1 : MatrixFamily g ℤ) = -1 from (cast_int_neg _).trans (congrArg _ cast_int_one),
      ((routing_lower_bound g).2.2.1 _).2] at rho_inv_mul_rho
    exact ⟨_, (hMulLeftLe g).1 σ _ _ _ _ _ _ m1 rho_inv_mul_rho, by
      simp only [congr_iff_reduce_eq, map_mul, u4, congr_iff_reduce_eq.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩
end PureShimura2.HasPermutationExpansion
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.PadicLimits
open Matrix
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex ex intToRat)
theorem level_root_bound_of_normalized_galois {g M : ℕ} (hM : 0 < M) (d3 : 3 ∣ M) (H : Siegel2.NormalizedThetaGaloisAtLevel g M) : PureShimuraBounds2.UniformConstantBounds.expansionHeightConst g (ex (1 / (2 * M ^ 2))) := by
  have n0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨IsIntegral.of_pow (n := 2 * M ^ 2) (by positivity) ?_, fun σ s τ t => ?_⟩
  · have : ((2 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / (2 * M ^ 2))) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [ex, ← Complex.exp_nat_mul, this, Complex.exp_two_pi_mul_I]; exact isIntegral_one
  obtain ⟨τ', v, m, k, e1, e2⟩ := H σ τ t
  rw [s, ex, ex, Complex.exp_eq_exp_iff_exists_int] at e2
  obtain ⟨j, e2⟩ := e2
  have e3 : (1 : ℂ) = k + j * (2 * M ^ 2) := by
    have := mul_left_cancel₀ Complex.two_pi_I_ne_zero
      (e2.trans (show _ = 2 * Real.pi * Complex.I * (k / (2 * M ^ 2) + j) by ring))
    field_simp at this; linear_combination this
  have hOneEqZ : (1 : ℤ) = k + j * (2 * M ^ 2) := by exact_mod_cast e3
  refine ⟨τ', v, m, fun a b => ?_⟩
  have c := m.action_entry_compatible 3 (2 * M ^ 2) (by positivity) (Dvd.dvd.mul_left (dvd_pow d3 two_ne_zero) 2) a b
  obtain ⟨r, rfl⟩ := d3
  have d : (3 : ℤ) ∣ k - 1 := ⟨-(j * 6 * r ^ 2), by push_cast at hOneEqZ; linear_combination -hOneEqZ⟩
  have : ((3 : ℕ) : ℤ) ∣ (fromBlocks (k • 1) 0 0 1 - 1 : MatrixFamily g ℤ) a b := by
    rcases a with a | a <;> rcases b with b | b
    · by_cases h : a = b
      · subst h; simpa only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Nat.cast_ofNat] using d
      · simp only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_ne h, one_apply_ne (Sum.inl_injective.ne h), smul_zero, sub_zero, dvd_zero]
    all_goals simp [one_apply]
  rw [e1] at c
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using dvd_add c this
end PureShimura2.HasPermutationExpansion.PadicLimits
end
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Siegel2 Siegel2.GaloisActionOnDomainPoints
open scoped Kronecker
variable {g : ℕ}
theorem bounded_constant_of_minor_norm (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) {g : ℕ} (z₀ : PureShimuraBounds2.UniformConstantBounds.CellAssignment g R₀) : ExistsAckBounded 20 R₀ (PureShimuraBounds2.UniformConstantBounds.PermutationStatement g) := by
  obtain ⟨c₀, c₁, c₂, C, ⟨c0, red⟩, ⟨c1, hcOneSpec⟩, ⟨c2, s1⟩, hBound, hA⟩ := z₀.red
  have finiteness_branch_of_auxiliary_results := lt_min c1 c2
  replace hBound := PureShimura2.R.constant_bound_of_reduction_condition hBound
  have io := z₀.io
  obtain ⟨A, hA, hALe⟩ : ∃ A : ℕ, C ≤ A ∧ A ≤ R₀ := ⟨_, hA, le_rfl⟩
  obtain ⟨c, hc, finalCost⟩ : ∃ c, (∀ x : ℕ, ((2 * (A * (x * (x * Fintype.card (SymplecticIndex g × SymplecticIndex g)) + 1)) + 1) ^ Fintype.card (SymplecticIndex g × SymplecticIndex g)) ^
      Fintype.card (SymplecticIndex g × SymplecticIndex g) ≤ (x + 2) ^ c) ∧ c ≤ PureShimuraBounds2.A 20 R₀ :=
    ⟨_, fun x => pow_le_pow_mul7 (pow_le_pow_mul7 (add_le_pow_add_succ2 (mul_le_pow_add9 (le_add_two_pow_self 2) (mul_le_pow_add9 (le_add_two_pow_self A) (add_le_pow_add_succ2 (mul_le_pow_add9 le_add_two_pow_one (mul_le_pow_add9 le_add_two_pow_one (le_add_two_pow_self _))) (le_add_two_pow_self 1)))) (le_add_two_pow_self 1)) _) _, by
      rw [Fintype.card_prod]; exact (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))⟩
  refine ⟨c, finalCost, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : ApproximableFamily _ fun τ => IsReduced3 c₀ τ ∧ HasBoundedIsogeny δ (Siegel2.act2 γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.act2 routing_lower_bound h₁ h₂ _ _⟩⟩
  generalize Siegel2.act2 γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (SymplecticIndex g × SymplecticIndex g)) + 1) = X
  have : ∀ τ, IsReduced3 c₀ τ ∧ HasBoundedIsogeny δ τ₁ τ → ∃ M : Matrix (SymplecticIndex g × SymplecticIndex g) (SymplecticIndex g × SymplecticIndex g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, intMatrixToReal2 M *ᵥ w = lowerUnit T → T * hcLe2 τ₁ = hcLe2 τ * T) ∧ ∃ φ w, IsUnit φ ∧ intMatrixToReal2 M *ᵥ w = lowerUnit φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 e3 using fun q : SymplecticIndex g × SymplecticIndex g => e (height_mul2 (single q.1 q.2 1)) (is_integral_cast_int _)
    choose Z hDataZ using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (SymplecticIndex g × SymplecticIndex g) (SymplecticIndex g × SymplecticIndex g) ℝ, P = Matrix.of fun p q => lowerUnit (auxWidth ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : intMatrixToReal2 (Matrix.of fun p q : SymplecticIndex g × SymplecticIndex g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [intMatrixToReal2, height_mul2, hP, lowerUnit] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hDataZ q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((mulVec_eq_zero_of_det_ne_zero _ (SymplecticIndex g) _ _ _ finiteness_branch_of_auxiliary_results ((mulVec_eq_zero_of_det_ne_zero _ (SymplecticIndex g) _ _ _ c1 (hcOneSpec τ r).1).1 _ finiteness_branch_of_auxiliary_results (min_le_left _ _))).2 _ _
      ((mulVec_eq_zero_of_det_ne_zero _ (SymplecticIndex g) _ _ _ c2 (s1 _ _ (hcOneSpec τ₁ r₁).1).2).1 _ finiteness_branch_of_auxiliary_results (min_le_right _ _))).1
    have hKronecker := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, lowerUnit (auxWidth ℝ ψ) ᵥ* (extendModuli τ ⊗ₖ (extendModuli τ₁)⁻¹ * P) = lowerUnit (auxWidth ℝ ψ) ᵥ* (extendModuli τ ⊗ₖ (extendModuli τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := vecFlatten_kronecker_form_eq_trace p1 (transpose_mul_hodgeMetric l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (auxWidth ℝ (φ q))).trans ?_
      rw [← cast_adjoint, ← map_mul, trace_ratCast2, e3 q ψ m, ← trace_ratCast2, map_mul, cast_adjoint, ← this,
        show lowerUnit (auxWidth ℝ (height_mul2 (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [lowerUnit, height_mul2]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [lowerUnit, height_mul2, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize extendModuli τ ⊗ₖ (extendModuli τ₁)⁻¹ = G at w hKronecker k
    have s : Gᵀ = G := hKronecker.1
    have k1_2 : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have k2 : Pᵀ * G = G * P := by
      have := congrArg transpose k1_2
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, k1_2, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, hJCondition, hSum⟩ := PureShimura2.R.trace_idempotent_eq_nat_le_card (hKronecker.isUnit.mul_left_cancel (by rw [← mul_assoc, ← k2, mul_assoc, k1_2]) : P * P = P)
    have hLower8 : P * P = P := hKronecker.isUnit.mul_left_cancel (by rw [← mul_assoc, ← k2, mul_assoc, k1_2])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • lowerUnit (auxWidth ℝ φ₀), u.map (auxWidth ℝ), ?_⟩
    · have := hBound G _ 1 1 _ (δ * (δ * Fintype.card (SymplecticIndex g × SymplecticIndex g)) + 1) (one_mul 1) (by simpa [intMatrixToReal2] using w) hKronecker.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, k2, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, hLower8, trace_smul, trace_smul, hSum, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • auxWidth ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, lowerUnit, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← k2, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit hKronecker.isUnit this
  choose! f f1 f2 hCombined3 using this
  refine approximableFamily_of_injective (boundedSupport_pi fun _ => boundedSupport_pi fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := hCombined3 τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))
end PureShimura2.HasPermutationExpansion
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel2.ThetaAndLieBounds IntermediateField
variable {g : ℕ}
open Siegel2.ThetaAndLieBounds.T in
theorem bounded_constant_of_level_base (h2 : GramDeterminantBounds) (d1 : ThetaStandardAndRational) (f1 : ThetaMatrixArithmetic.pairedRowProduct) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (m₀ : M ≤ R₀)
    (io : Fintype.card (SymplecticIndex g) ≤ R₀) : ExistsAckBounded 9 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionDegreeConst g M) := by
  classical
  have hMPos : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (LayeredIndex g M → LayeredIndex g M)) ×ˢ
    Fintype.piFinset fun _ : LayeredIndex g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fun,
      Fintype.card_fin, (isPrimitiveRoot_level hM).card_nthRootsFinset]
    exact (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, hMulLeftLe⟩ := f1 k (LayeredIndex g M × LayeredIndex g M) (fun p => valueRatio M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * thetaConstantAtLevel M w.2 (w.1.1 p.2) / (w.1.2 p.1 * thetaConstantAtLevel M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, hKappaMem7, v⟩ := m.val
      obtain ⟨π, ζ, hTraceBounds, -, hTopGram⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := hTopGram τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff hMPos.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 scaled_C_zero_add_beta_le_C_zero_aux using fun c : LayeredIndex g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (thetaConstantAtLevel M τ c) = κ / s * (ξ c / ζ (f c) * thetaConstantAtLevel M (Siegel2.act2 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using hTraceBounds (f c)
        rw [scaled_C_zero_add_beta_le_C_zero_aux] at this
        rw [s2, show σ (thetaConstantAtLevel M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), Siegel2.act2 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset hMPos _).2 (by rw [div_pow, x1, hTraceBounds, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [valueRatio, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero hKappaMem7 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => hMulLeftLe (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩
end PureShimura2.HasPermutationExpansion
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel2.ThetaAndLieBounds IntermediateField
variable {g : ℕ}
theorem bounded_constant_of_theta_dependence (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hThetaAux24 : ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct) {g : ℕ} (z₀ : PureShimuraBounds2.UniformConstantBounds.CellAssignment g R₀) : ExistsAckBounded 10 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionAuxConst g) := by
  obtain ⟨M, m₀, hM, d, ⟨_, 𝒯, b⟩, a1, -⟩ := z₀.level2
  have d3 : 3 ∣ M := dvd_trans ⟨4, rfl⟩ d
  have hRouting := exists_near_integer_galois_period routing_lower_bound (GaloisActionOnDomainPoints.galois_composition_and_level_four l1 routing_lower_bound) hThetaAux24 c2 hM (dvd_trans ⟨3, rfl⟩ d) b a1
  obtain ⟨C, finalCost, zilber_pink_of_orthogonal_to_both⟩ := bounded_constant_of_level_base B₀ routing_lower_bound hThetaAux24 f1 b hM m₀ z₀.io
  have exists_central_inv_casimir : IsIntegral ℚ _ := ((isPrimitiveRoot_level hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional exists_central_inv_casimir
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, PureShimuraBounds2.Setup6.segmentProfile B₀ ((PureShimuraBounds2.UniformConstantBounds.survives (isPrimitiveRoot_level hM) (by positivity)).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))) finalCost,
    fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := zilber_pink_of_orthogonal_to_both τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := hRouting τ k₁ σ b s
    exact ⟨v, x, congr_iff_reduce_eq.2 ((congr_iff_reduce_eq.1 (x.action_entry_compatible 3 M hM d3)).trans (congr_iff_reduce_eq.1 (matrix_congr_of_dvd d3 y)))⟩
end PureShimura2.HasPermutationExpansion
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel2.GaloisActionOnDomainPoints IntermediateField
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 ValuationMatrixBounds frobeniusData_and2 isPrimitiveRoot_level)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem sizeCeiling_field_degree {g M : ℕ} (hM : 0 < M) (m₀ : M ≤ R₀) (zilber_pink_of_orthogonal_to_both : ExistsAckBounded 9 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionDegreeConst g M)) : ExistsAckBounded 10 R₀ fun C => ∀ (k : ComplexSubfield) (τ : CoordinateFamily g),
    FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → IsGaloisConjugateUpToGroup σ τ) →
      ∃ k₁, Support2 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨C, finalCost, zilber_pink_of_orthogonal_to_both⟩ := zilber_pink_of_orthogonal_to_both
  have exists_central_inv_casimir : IsIntegral ℚ _ := ((isPrimitiveRoot_level hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional exists_central_inv_casimir
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, PureShimuraBounds2.Setup6.segmentProfile B₀ ((PureShimuraBounds2.UniformConstantBounds.survives (isPrimitiveRoot_level hM) (by positivity)).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))) finalCost,
    fun k τ f h => ?_⟩
  obtain ⟨k₁, -, a, b⟩ := zilber_pink_of_orthogonal_to_both τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)
end PureShimura2.HasPermutationExpansion
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel2.GaloisActionOnDomainPoints IntermediateField
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 ValuationMatrixBounds frobeniusData_and2 isPrimitiveRoot_level)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem sizeCeiling_of_components (routing_lower_bound : GramDeterminantBounds) (locUnif : LocalUniformization) (energyBounds : SubvarietyBasicProperties) (minLie : MinimalLieDomainProperties) (hBlock5 : BlockLieProducts) (hThetaAux24 : ThetaAndLieBounds.ThetaStandardAndRational) (f1 : ThetaMatrixArithmetic.pairedRowProduct) {g : ℕ} (z₀ : PureShimuraBounds2.UniformConstantBounds.CellAssignment g R₀) :
    ExistsAckBounded 25 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionDenomConst g) := by
  obtain ⟨M, m₀, hM, -, ⟨_, 𝒯, hTSpec2⟩, -, a, a₀, b, b₀, finalCost⟩ := z₀.level2
  obtain ⟨C, c₀, dg⟩ := sizeCeiling_field_degree B₀ hM m₀ (bounded_constant_of_level_base B₀ routing_lower_bound hThetaAux24 f1 hTSpec2 hM m₀ z₀.io)
  obtain ⟨e, e₀, defectIdeal⟩ := z₀.defectIdeal
  obtain ⟨c, hc, c₁⟩ : ∃ c, (∀ x : ℕ, ((a * (C * x) ^ b + 2) ^ e + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ PureShimuraBounds2.A 25 R₀ :=
    ⟨_, fun x => pow_le_pow_mul7 (add_le_pow_add_succ2 (pow_le_pow_mul7 (add_le_pow_add_succ2 (mul_le_pow_add9 (le_add_two_pow_self a) (pow_le_pow_mul7 (mul_le_pow_add9 (le_add_two_pow_self C) le_add_two_pow_one) b)) (le_add_two_pow_self 2)) e) (le_add_two_pow_self 2)) e, (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))⟩
  refine ⟨c, c₁, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := finalCost _ τ i.1 (support_degree_bot_of_supported i)
  obtain ⟨m1, rho_inv_mul_rho⟩ := (locUnif g).2.2.2.2 τ i.1
  have n1 := ((hBlock5 g τ).2.1 _ h1).1
  have hComponent11 := ((hBlock5 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → lieLocus x τ ⊆ lieLocus y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : lieLocus (Siegel2.partner τ) τ = lieLocus 𝔥 τ := ((((energyBounds g _ τ hComponent11).2.2.2.1 _ n1).2 (mono (rho_inv_mul_rho _ h1.2.2))).2 h2.le)
  obtain ⟨ambientLie, hOneLeI, hThreeLeTwoPow, hOneLeCo, hKCoLe⟩ := (minLie g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (minLie g ambientLie τ).2 hThreeLeTwoPow
  obtain ⟨-, hTSpec, hScalarsFormula⟩ := (minLie g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := defectIdeal 𝔥 ambientLie τ N n1 hThreeLeTwoPow.1 hOneLeI hKCoLe p1 h3
  obtain ⟨N₂, hImageEq, hImageSpec⟩ := defectIdeal ambientLie 𝔩 τ N₁ hThreeLeTwoPow.1 t.1 (hScalarsFormula _ τ hThreeLeTwoPow.1 (by rw [hOneLeCo, ← w]; exact mono m))
    ((p2 _ τ hComponent11 (by rw [hOneLeCo, w])).trans (rho_inv_mul_rho _ (((locUnif g).2.2.1 𝔩 _).2 t.1.2.2))) hTSpec r2
  refine ⟨N₂, hImageEq.trans (le_trans ?_ (hc _)), hImageSpec⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr
end PureShimura2.HasPermutationExpansion
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel2.GaloisActionOnDomainPoints
open Siegel2.ThetaAndLieBounds (ComplexSubfield ValuationMatrixBounds ThetaStandardAndRational trace_form_nondegenerate frobeniusData_and2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : ComplexSubfield) (τ : CoordinateFamily g) {N N' : ℕ}
variable {k τ}
theorem bounded_constant_of_full_framework (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (minLie : MinimalLieDomainProperties) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (a1 : NormalizedThetaGaloisExistence) (hThetaAux24 : ThetaStandardAndRational)
    (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct) {g : ℕ} (z₀ : PureShimuraBounds2.UniformConstantBounds.CellAssignment g R₀) (z₁ : PureShimuraBounds2.UniformConstantBounds.CellAssignment (FrameworkConditions g) R₀) : ExistsAckBounded 30 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionGrowthConst g) := by
  obtain ⟨c, c₀, d1⟩ := sizeCeiling_of_components B₀ routing_lower_bound locUnif energyBounds minLie hBlock5 hThetaAux24 f1 z₀
  obtain ⟨e, e₀, d2⟩ := sizeCeiling_of_components B₀ routing_lower_bound locUnif energyBounds minLie hBlock5 hThetaAux24 f1 z₁
  obtain ⟨C, C₀, d3⟩ := bounded_constant_of_theta_dependence B₀ l1 routing_lower_bound hThetaAux24 c2 f1 z₀
  obtain ⟨c', hc, c₁⟩ : ∃ c, (∀ x : ℕ, (C * x + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ PureShimuraBounds2.A 29 R₀ :=
    ⟨_, fun x => pow_le_pow_mul7 (add_le_pow_add_succ2 (mul_le_pow_add9 (le_add_two_pow_self C) le_add_two_pow_one) (le_add_two_pow_self 2)) e, (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))⟩
  refine ⟨c' + c, (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → IsGaloisConjugateUpToGroup σ τ := fun σ s => by
    obtain ⟨v, hv⟩ := o σ s
    exact ⟨τ, v, 1, hv, by rw [(routing_lower_bound g).1, show intToRat (1 : SubFamily g).1 = 1 from cast_int_one, ((routing_lower_bound g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, hComponent11⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', k1_2, k2, hLower8, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, IsGaloisConjugateUpToGroup] using sf σ s
  rw [Finset.card_singleton, mul_one] at hLower8
  obtain ⟨b, exists_injective_family_of_distinct_fibers, b1, b2⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, intToRat A ∈ 𝔩 → b • A ∈ galoisLevelSubring k τ N := by
    by_contra! hn
    choose! F hFirstFamily A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => hFirstFamily b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, exists_injective_family_of_distinct_fibers, b1, b2⟩ := exists_pos_smul_mem_galoisLevelSubring l1 routing_lower_bound locUnif overflow_le_bucket_capacity map_arithmeticAction2 a1 k1_2 (fun τ 𝔩 => d2 k' τ 𝔩 k2) o' t m p
    replace b1 := b1.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hLower8 2) e).trans (hc _))
    exact hF b exists_injective_family_of_distinct_fibers b1 (levelRing_antitone p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨exists_injective_family_of_distinct_fibers, b1⟩)) (b2 _ (hA b exists_injective_family_of_distinct_fibers b1)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul b1 n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    exists_congruent_closure_element l1 routing_lower_bound t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := hComponent11 (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show intToRat (b • A) = _ from cast_int_nsmul b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (b2 N h0 A a) _
end PureShimura2.HasPermutationExpansion
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.PadicLimits
open Matrix BinaryPolynomial2 Filter Topology IntermediateField
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 intToRat)
theorem bounded_constant_of_scheme_data (a3 : Siegel2.GaloisInverseAndCommutantTransport) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (hFlatRep : GaloisTransportOfRealizations) (hAuxGen4 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (hControl5 : uniformImpliesSemisimpleData) (S : Scheme2) (D : Datum2) {g : ℕ} (z₀ : PureShimuraBounds2.UniformConstantBounds.CellAssignment g R₀) :
    ExistsAckBounded 9 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionStatementConst S D g) := by
  obtain ⟨M, m₀, hM, d₀, -, a1, -⟩ := z₀.level2
  obtain ⟨ζ, ⟨exists_central_inv_casimir, mk⟩, z₁⟩ : ∃ ζ, PureShimuraBounds2.UniformConstantBounds.expansionHeightConst g ζ ∧ Module.finrank ℚ ℚ⟮ζ⟯ ≤ 2 * M ^ 2 := ⟨_, level_root_bound_of_normalized_galois hM (dvd_trans ⟨4, rfl⟩ d₀) a1,
    PureShimuraBounds2.UniformConstantBounds.survives (by exact_mod_cast Siegel2.ThetaAndLieBounds.isPrimitiveRoot_ex_inv (n := 2 * M ^ 2) (by positivity)) (by positivity)⟩
  obtain ⟨_, hControl5⟩ := hControl5 D g
  have := adjoin.finiteDimensional exists_central_inv_casimir
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, z₁.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (zilber_pink_of_orthogonal_to_both D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, finiteness_branch_of_auxiliary_results⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, hRe, d, p, H⟩ := hFlatRep S D g U ρ σ y y u τ τ' v un.re mu mv finiteness_branch_of_auxiliary_results
  obtain ⟨u', mu', hInv⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', hvPrimeMem, hvPrimeSpec⟩, en⟩ := a3 g σ τ τ' v mv
  choose V UniformBoundStatement ValuationDenominatorBound _ using fun (l : ℕ) (_ : Fact l.Prime) => exists_padic_unit_limit l mv.action_entry_compatible hvPrimeMem.action_entry_compatible hvPrimeSpec
  choose w hWidthBound periodVector3 cube_apply_eq_zero using fun (l : ℕ) (_ : Fact l.Prime) =>
    exists_padic_unit_limit l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 hInv
  have c1 := hAuxGen4 _ _ _ _ _ _ mu un.re.1
  have c2 := hAuxGen4 _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => mem_of_mem_span_baseChange (K := ℚ_[2]) (by
    have := isActiveSlot (periodVector3 2 f) hRe _ (isActiveSlot (cube_apply_eq_zero 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := embed2 (V 2 f)
  have k : ∀ b ∈ centralizerAlgebra U ρ i, (∀ l h, (V l h).1 * auxWidth _ b = auxWidth _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      auxWidth ℝ (γ.1 * b * γ⁻¹.1) * hcLe2 τ' = hcLe2 τ' * auxWidth ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', k1_2, k2⟩ := en b ((hControl5 y U ρ τ i un).hCommute27 b m).1.symm
    rw [hγ b b' (hIgnore (ValuationDenominatorBound 2 f) k1_2)]
    exact ⟨fun l h => hIgnore (ValuationDenominatorBound l h) k1_2, k2.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨UniformBoundStatement l h, hWidthBound l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨isActiveSlot (periodVector3 l h) c1 x m, isActiveSlot (cube_apply_eq_zero l h) c2 x m⟩, exists_valuation_lt_one (periodVector3 l h) (ValuationDenominatorBound l h) hRe p H x m⟩⟩, v, mv⟩
  have e : degree4 (V 2 f)⁻¹.1 * degree4 (V 2 f).1 = 1 := by rw [← degree_mul4, Units.mul_inv, degree_basis]
  rw [cast_adjoint, cast_adjoint, ← one_mul ((V 2 f).1 * _), ← one_mul (degree4 _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (degree4 (V 2 f).1),
    lieCenter mv (ValuationDenominatorBound 2 f), ← mul_assoc (degree4 (V 2 f).1), adjoint_intertwine ((k b m).1 2 f) rfl rfl, mul_assoc]
end PureShimura2.HasPermutationExpansion.PadicLimits
end
end
