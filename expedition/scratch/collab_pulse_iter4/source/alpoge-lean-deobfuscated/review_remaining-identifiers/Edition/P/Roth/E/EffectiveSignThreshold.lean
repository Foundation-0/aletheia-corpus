/- Reading edition
Given structural conditions on class forms and computable bounds on their data, derives a
computable threshold from which each nonempty class has the same strict sign as its
dominant part.
-/

import P.Roth.D.DominantPartRepresentationInvariance
import P.Roth.D.DominantModulusEventualDominance
import P.Roth.S.SubspaceArithmeticCorollaries
import P.Roth.S.SimpleRecurrenceStepData

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem sign_threshold_with_bounds {A : ℕ → ℕ → ℕ → ℕ → ℕ} {auxBound3 : ℕ → ℕ → ℕ}
    {B : ℕ → ℕ → ℕ} (hA : InfinitePlaceExponentialSumBounds A) (hC : GeneratorDiscriminantBounds auxBound3)
    (hClassFormCanonical : ClassFormCanonical) (hLift66 : AlgebraicDataBoundWith B) :
    StrictDominantSignAgreement fun k H => combinedGapThreshold A auxBound3 k (B k H) := by
  intro k H a u hu r hr s β Q hQ hs m hm
  obtain ⟨K, instField, iN, σ, τ, hDeg, hστ, hRel⟩ := hLift66 k H a u hu
  obtain ⟨s', α, P, D, hD0, -, hAlphaAux, hBControl, hClassForm⟩ := hRel r hr
  obtain ⟨hRes, hnr, hconj⟩ := hClassFormCanonical k H a u hu r hr s' _ _ hClassForm
  rw [dominantPart_repr_invariant hQ hClassForm]
  have hSigmaDNe : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hs' : 0 < s' := by
    obtain ⟨j, -⟩ := exists_matching_class_term exp_poly_coefficients_unique hQ hClassForm ⟨0, hs⟩
    exact Fin.pos j
  have hDegEq : ∀ i, (C (σ D)⁻¹ * (P i).map σ).natDegree = (P i).natDegree := fun i => by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hSigmaDNe), Polynomial.natDegree_map]
  have hSumDegLe : ∑ i, ((P i).natDegree + 1) ≤ k := by simpa only [hDegEq] using hRes
  have hDegLeK : ∀ i, (P i).natDegree ≤ k := fun i => by
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hnk : s' ≤ k := by
    have h1 : ∑ _i : Fin s', (1 : ℕ) ≤ ∑ i, ((P i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hP0 : ∀ i, P i ≠ 0 := fun i h => hClassForm.2.2.1 i (by simp [h])
  have hα : hasNondegenerateBases α := by
    refine ⟨fun i h => hClassForm.2.1 i (by simp [h]), fun i j hij p hp h1 => hnr.2 i j hij p hp ?_⟩
    have := congrArg σ h1
    rw [map_pow, map_div₀, map_one] at this
    exact this
  have hAlphaBound6 : ∀ i, IsIntegralWithHouseBound ((B k H : ℝ) + 1) (α i) := fun i =>
    ⟨(hAlphaAux i).1, fun φ => ((hAlphaAux i).2 φ).trans (by linarith)⟩
  have hCoeffInt : ∀ i j, IsIntegralWithHouseBound ((B k H : ℝ) + 1) ((P i).coeff j) := fun i j =>
    ⟨(hBControl i j).1, fun φ => ((hBControl i j).2 φ).trans (by linarith)⟩
  have hNormLeMax : ∀ i, ‖σ (α i)‖ ≤ dominantModulus2 fun i => σ (α i) := fun i => by
    unfold dominantModulus2
    have := Finset.le_sup (f := fun i => ‖σ (α i)‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hs'⟩, Finset.mem_univ _⟩
    fun i => ‖σ (α i)‖₊
  have hR : ∃ i, ‖σ (α i)‖ = dominantModulus2 fun i => σ (α i) :=
    ⟨i₀, by unfold dominantModulus2; rw [hi₀]; rfl⟩
  set T := ∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = dominantModulus2 fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT
  set T' := ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = dominantModulus2 fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT'
  have hlt : ‖T'‖ < ‖T‖ :=
    dominant_sum_beats_rest hA hC σ τ hστ α P hnk hDeg hα hP0 hDegLeK hAlphaBound6 hCoeffInt hR hNormLeMax m hm
  have huEq : (u (skolemResiduePeriod k * m + r) : ℂ) =
      (σ D)⁻¹ * ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m := by
    rw [hClassForm.2.2.2 m, exponentialPolynomialValue, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_natCast]
    ring
  have hsplit : ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m = T + T' :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS : ∑ i ∈ maximalModulusIndices (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m = (σ D)⁻¹ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_natCast, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    ring
  have hImZero : (∑ i ∈ maximalModulusIndices (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m).im = 0 :=
    dominant_sum_im_zero hClassForm.1 hconj (m : ℝ) m
  rw [hS] at hImZero
  have hV : realDominantPart (fun i => σ (α i)) (fun i => C (σ D)⁻¹ * (P i).map σ) m m =
      ((σ D)⁻¹ * T).re := by
    unfold realDominantPart
    rw [hS]
  have hu' : (u (skolemResiduePeriod k * m + r) : ℝ) = ((σ D)⁻¹ * T).re + ((σ D)⁻¹ * T').re := by
    have h := congrArg Complex.re huEq
    rw [hsplit, mul_add, Complex.add_re, Complex.intCast_re] at h
    exact h
  rw [hV, hu']
  have hc : 0 < ‖(σ D)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hSigmaDNe)
  have hw : |((σ D)⁻¹ * T').re| < |((σ D)⁻¹ * T).re| := by
    have h1 : |((σ D)⁻¹ * T').re| ≤ ‖(σ D)⁻¹ * T'‖ := Complex.abs_re_le_norm _
    have h2 : ‖(σ D)⁻¹ * T‖ = |((σ D)⁻¹ * T).re| := by
      conv_lhs => rw [show (σ D)⁻¹ * T = ((((σ D)⁻¹ * T).re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [hImZero])]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul] at h1 h2
    calc _ ≤ ‖(σ D)⁻¹‖ * ‖T'‖ := h1
      _ < ‖(σ D)⁻¹‖ * ‖T‖ := mul_lt_mul_of_pos_left hlt hc
      _ = _ := h2
  rcases lt_trichotomy ((σ D)⁻¹ * T).re 0 with h | h | h
  · rw [abs_of_neg h] at hw
    have := (abs_lt.mp hw).2
    exact mul_pos_of_neg_of_neg (by linarith) h
  · rw [h, abs_zero] at hw
    exact absurd hw (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at hw
    have := (abs_lt.mp hw).1
    exact mul_pos (by linarith) h

theorem sign_threshold_effective (hIndepAux11 : ClassFormCanonical)
    (hLift66 : AlgebraicDataBoundEffective) : ComputableSignAgreementThreshold := by
  obtain ⟨A, hAProp, hA⟩ := simple_data_computable
  obtain ⟨auxBound3, hCProp, hC⟩ := cube_bound_computable_exists
  obtain ⟨B, hBc, hB⟩ := hLift66
  exact ⟨fun k H =>
      combinedGapThreshold (fun n e d t => A (n, e, d, t)) (fun N d => auxBound3 (N, d)) k (B k H),
    computable_combined_gap_threshold hAProp hCProp hBc, sign_threshold_with_bounds hA hC hIndepAux11 hB⟩

end ArithmeticCore.Roth2.Positivity2
