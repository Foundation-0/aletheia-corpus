/- Reading edition
Bounds Euclidean norms using entries of an inverse positive definite matrix and expresses
transformed imaginary diagonal entries as sums of real quadratic forms.
-/

import Mathlib
import P.MixedShimura.S.ShiftedPathsAndLiftCompatibility
import P.MixedShimura.A.AnalyticUniformizationFramework
import P.Siegel.M.ModerateGrowthSubalgebra
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.SymplecticGrowth
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
variable {G g r : ℕ}

theorem dot_self_le_mul_of_inv_entry_bound {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {c t : ℝ} (h : ∀ i j, |Y⁻¹ i j| ≤ c) (ht : g * c < t)
    (h0 : 0 < t) (m : Fin g → ℝ) : m ⬝ᵥ m ≤ t * (m ⬝ᵥ Y *ᵥ m) := by
  have hs : Yᵀ = Y := hY.1
  have a1 := hermitianDomain2 (S := -Y⁻¹) (IsSymm.neg hY.inv.1) (fun i j => by rw [Matrix.neg_apply, abs_neg]; exact h i j) ht
  have a2 := ((hY.inv.posSemidef.conjTranspose_mul_mul_same (t • Y - 1)).add a1.posSemidef).dotProduct_mulVec_nonneg m
  rw [conjTranspose_eq_transpose_of_trivial, show (t • Y - 1)ᵀ * Y⁻¹ * (t • Y - 1) + (-Y⁻¹ + t • 1) = t • (t • Y - 1) by
    simp only [transpose_sub, transpose_smul, transpose_one, hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, mul_nonsing_inv _ hY.det_pos.ne'.isUnit,
      nonsing_inv_mul _ hY.det_pos.ne'.isUnit]
    module, star_trivial, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    one_mulVec] at a2
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right a2 h0 |> fun h => h)

theorem growth_estimate_of_matrix_bounds : CurveHeightBoundImplication := by
  rintro hBound2 hLower g r m _ U H β ⟨hβ, hOmegaPos, C₂, h2⟩
  obtain ⟨C₁, h1⟩ := H.tagCoordMap
  have hm := fun u hu => H.mem _ (hOmegaPos (x := u) hu)
  obtain ⟨C, hCNonneg, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ upperHalf, ∀ i j, |(hSignSq (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
    have hLogNonneg : 0 ≤ Real.log (2 + |C₂|) := Real.log_nonneg (by linarith [abs_nonneg C₂])
    refine ⟨|C₁| * (Real.log (2 + |C₂|) + |C₂|), by positivity, fun u hu i j => (h1 _ (hOmegaPos hu) i j).trans ?_⟩
    have h0 : 0 < u.im := hu
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (Real.log_nonneg (by linarith [norm_nonneg (U.x (β u))])) (abs_nonneg _)
    have a1 : 1 ≤ Real.exp (|C₂| * u.im) := Real.one_le_exp (by positivity)
    have a2 := (h2 u hu).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) h0.le)) (Real.exp_pos _).le (abs_nonneg _))
    have a3 := Real.log_le_log (x := 2 + ‖U.x (β u)‖) (y := (2 + |C₂|) * Real.exp (|C₂| * u.im)) (by positivity) (by linarith)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at a3
    nlinarith [mul_nonneg hLogNonneg h0.le, abs_nonneg C₂]
  obtain ⟨N, w, a1, a2⟩ := shift hBound2 hβ hm hC
  obtain ⟨C', hC'⟩ := hLower _ _ a1 fun u hu => (a2 u hu).1
  have hs : ∀ u ∈ upperHalf, upperTriangularCoords (tau2 (sym (β u))) ∈ heightSubmodule g := fun u hu =>
    show sym _ ∈ siegelProof g from (sym_unsym_of_transpose_eq (upper_block_isSymm _)).symm ▸ (hm u hu).2
  obtain ⟨C'', hC''⟩ := hLower g (fun u => upperTriangularCoords (tau2 (sym (β u)))) (fun u hu => (upper_block_coords_analytic _).comp (hβ u hu)) hs
  obtain ⟨K, hOneLeK, hTwoCLeK, hLinearLeK, hCppLeK, hRestLeK⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * C ≤ K ∧ |C'| * 5 + |N| * 3 * ‖w‖ ≤ K ∧ |C''| * 5 ≤ K ∧
      g * (|C''| * 5) < K := by
    have b1 : 0 ≤ |C'| * 5 + |N| * 3 * ‖w‖ := by positivity
    have b2 : 0 ≤ |C''| * 5 := by positivity
    have hTermNonneg29 : 0 ≤ g * (|C''| * 5) := by positivity
    refine ⟨1 + 2 * C + (|C'| * 5 + |N| * 3 * ‖w‖) + |C''| * 5 + g * (|C''| * 5), ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨K, hOneLeK, fun u hx hy => ?_⟩
  have h0 : 0 < u.im := by linarith
  have hu : u ∈ upperHalf := h0
  have b1 : u.im ≤ Real.exp (K * u.im) := by nlinarith [Real.add_one_le_exp (K * u.im)]
  have hExpPos := Real.exp_pos (K * u.im)
  have b2 : ackermannBound2 u ≤ 5 * Real.exp (K * u.im) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b1 (by norm_num))
    rw [ackermannBound2, div_le_iff₀ h0, Complex.sq_norm, normSq_apply]
    simp only [add_re, I_re, add_zero, add_im, I_im]
    nlinarith [abs_le.1 hx]
  have hTermNonneg29 : ‖u + I‖ ≤ 3 * Real.exp (K * u.im) := by
    have := norm_add_le u I
    have := norm_le_abs_re_add_abs_im u
    rw [norm_I, abs_of_pos h0] at *
    linarith
  have hScaledBound15 : ∀ c : ℝ, c * ackermannBound2 u ≤ |c| * 5 * Real.exp (K * u.im) := fun c => by
    rw [mul_assoc]; exact mul_le_mul (le_abs_self c) b2 (ackermannBound_nonneg hu) (abs_nonneg c)
  refine ⟨⟨fun p => ((hC'' u hu).1 p).trans ((hScaledBound15 _).trans (mul_le_mul_of_nonneg_right hCppLeK hExpPos.le)),
    dot_self_le_mul_of_inv_entry_bound (hs u hu).2 (fun i j => ((hC'' u hu).2 (.inr i) (.inl j)).trans (hScaledBound15 _)) ?_ (by positivity)⟩,
    fun p => le_trans ?_ (mul_le_mul_of_nonneg_right hLinearLeK hExpPos.le), fun i j => ?_⟩
  · rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hRestLeK hExpPos
  · have c1 := ((hC' u hu).1 p).trans (hScaledBound15 _)
    have c2 := norm_sub_le ((β u + (N * (u + I)) • w) p) (N * (u + I) * w p)
    have hNormMulLe := mul_le_mul (mul_le_mul_of_nonneg_left hTermNonneg29 (abs_nonneg N)) (norm_le_pi_norm w p) (norm_nonneg _) (by positivity)
    rw [show (β u + (N * (u + I)) • w) p - N * (u + I) * w p = β u p from add_sub_cancel_right _ _, norm_mul, norm_mul,
      norm_real, Real.norm_eq_abs] at c2
    linarith
  · refine (Real.exp_le_exp.2 ((hC u hu i j).trans (?_ : _ ≤ K * u.im))).trans (le_mul_of_one_le_left hExpPos.le hOneLeK)
    nlinarith [mul_nonneg hCNonneg (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 hTwoCLeK) h0.le]

theorem conjTranspose_J_mul (τ : CoordinateFamily g) : (fromRows τ (1 : CoordinateFamily g))ᴴ * (Matrix.J (Fin g) ℂ * fromRows τ (1 : CoordinateFamily g)) = τ - τᴴ := by
  rw [Matrix.J, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]
theorem im_diag_eq_sum_quadratic_forms (γ : SubFamily g) {τ τ' D : CoordinateFamily g} (hτ' : τ'.IsSymm)
    (h : repMatrix ℂ γ * fromRows τ (1 : CoordinateFamily g) = fromRows τ' (1 : CoordinateFamily g) * D) (j : Fin g) : (τ j j).im =
      (fun i => (D i j).re) ⬝ᵥ τ'.map im *ᵥ (fun i => (D i j).re) + (fun i => (D i j).im) ⬝ᵥ τ'.map im *ᵥ fun i => (D i j).im := by
  have e1 : (repMatrix ℂ γ)ᴴ * Matrix.J (Fin g) ℂ * repMatrix ℂ γ = Matrix.J (Fin g) ℂ := by
    have hJMap : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
      ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
    have := congrArg (·.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 γ.2)
    simp only [Matrix.map_mul, hJMap] at this
    rw [show (repMatrix ℂ γ)ᴴ = γ.1ᵀ.map (Int.castRingHom ℂ) by ext i j; simp [repMatrix]]
    exact this
  have e2 : τ - τᴴ = Dᴴ * ((τ' - τ'ᴴ) * D) := by
    rw [← conjTranspose_J_mul, ← conjTranspose_J_mul, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (repMatrix ℂ γ)ᴴ, ← conjTranspose_mul, h, e1,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hImDiag := congrArg (fun A : CoordinateFamily g => (A j j).im) e2
  simp only [Matrix.mul_apply, Finset.mul_sum, im_sum, Matrix.sub_apply, conjTranspose_apply, sub_im, star_def, conj_im,
    sub_neg_eq_add] at hImDiag
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul (τ j j).im, hImDiag]
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hτ'.apply i k]
  simp only [mul_im, mul_re, sub_re, sub_im, conj_re, conj_im]
  ring

theorem estimate_of_level_and_lift_inputs : ThetaInverseGrowthImplication := by
  intro a2 hPrecond hSideCond g M 𝒯 hL
  obtain ⟨-, -, -, hPowNeZero, -, -, hDistEq, -⟩ := a2 g M 𝒯 hL
  obtain ⟨-, -, c', c, η, hc, hcc, -, hEtaSpec, -, hB⟩ := hL
  obtain ⟨C, δ, hδ, hDecay⟩ := hB.decay
  refine ⟨1 + g.factorial * c⁻¹ ^ g / δ ^ 2, g, fun v hvNeZero X hX hs => ?_⟩
  obtain ⟨γ, hγ⟩ := hEtaSpec _ hvNeZero
  replace hγ := latticeBound_mono hc hcc hγ
  obtain ⟨-, e1, e2, -⟩ := (hSideCond g v).2 γ ((hPrecond g).2.2.2 γ v hvNeZero).1
  rw [e1] at e2
  have b1 : ∀ (m : Fin g → ℝ) (i), c ^ 2 * m i ^ 2 ≤ m ⬝ᵥ (act2 γ.1 (sym v)).map im *ᵥ m := fun m i => by
    refine le_trans ?_ (hγ.2.2.2.1 m)
    rw [sq c, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hγ.2.1 i) (sq_nonneg _)).trans (Finset.single_le_sum
      (f := fun i => (act2 γ.1 (sym v) i i).im * m i ^ 2) (fun k _ => mul_nonneg (hc.le.trans (hγ.2.1 k)) (sq_nonneg _))
      (Finset.mem_univ i))) hc.le
  have b2 : ∀ i j, ‖den γ.1 (sym v) i j‖ ≤ c⁻¹ * X := fun i j => by
    have a1 := (add_le_add (b1 _ i) (b1 _ i)).trans_eq (im_diag_eq_sum_quadratic_forms γ hγ.1.1 e2 j).symm
    have a2 := (im_le_norm _).trans (hs.1 (finiteIndex j j))
    rw [← sym_apply_index2 v j j] at a2
    rw [le_inv_mul_iff₀ hc]
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, Complex.sq_norm, normSq_apply]
    nlinarith
  have hTermNonneg29 : ‖(den γ.1 (sym v)).det‖ ≤ g.factorial * (c⁻¹ * X) ^ g := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) b2
    rwa [Fintype.card_fin, nsmul_eq_mul] at this
  obtain ⟨⟨i, hi⟩, -⟩ := hDecay _ hγ
  have hScaledBound15 := pow_le_pow_left₀ hδ.le (hi.trans (norm_le_pi_norm _ i)) 2
  rw [hDistEq γ _ hvNeZero] at hScaledBound15
  have hNormPos := norm_pos_iff.2 (hPowNeZero _ hvNeZero)
  have hInvSqLe : ‖thetaConstantAtLevel M (sym v)‖⁻¹ ^ 2 ≤ g.factorial * c⁻¹ ^ g / δ ^ 2 * X ^ g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_pow, inv_mul_le_iff₀' (by positivity), mul_assoc _ _ (X ^ g),
      ← mul_pow]
    exact hScaledBound15.trans (mul_le_mul_of_nonneg_right hTermNonneg29 (by positivity))
  have hOneLePow := one_le_pow₀ hX (n := g)
  nlinarith [sq_nonneg (‖thetaConstantAtLevel M (sym v)‖⁻¹ - 1), inv_pos.2 hNormPos]

end MixedShimura2.AnalyticUniformization.SymplecticGrowth
