/- Reading edition
Uses failed positivity at γ and cancellation at zero to construct a bounded target whose
summed correlations have a negative quadratic leading term in the weight mass.
-/

module

public import P.Zeta.G.GroupCorrelationQuadraticForm
public import P.Zeta.C.CriticalLineMultiplicityConjugation
public import P.Zeta.R.ReciprocalWeightFourierTransform

@[expose] public section

namespace ZetaTheory.SpectralPositivity

open Complex

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem norm_correlationForm_le (θ e : G → ℂ) {b : ℝ} (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖correlationForm θ e‖ ≤ (∑ σ : G, ‖θ σ‖) * (Fintype.card G * b ^ 2) := by
  have h := norm_correlationForm_sub_le θ 0 e (a := 0) (fun τ => by simp) hb
  have hz : correlationForm θ 0 = 0 := by simp [correlationForm]
  simpa [hz] using h

theorem correlationForm_re_add_le (θ A e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖A τ‖ ≤ a) (hb : ∀ τ, ‖e τ‖ ≤ b) :
    (correlationForm θ (fun τ => A τ + e τ)).re ≤
      (correlationForm θ A).re + (∑ σ : G, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  have h := norm_correlationForm_sub_le θ A e ha hb
  have h2 := (le_abs_self _).trans
    (Complex.abs_re_le_norm (correlationForm θ (fun τ => A τ + e τ) - correlationForm θ A))
  rw [Complex.sub_re] at h2
  linarith

theorem exists_target_negative_quadratic_bound (D : LogDerivDecomposition sh) (h0 : ∑ σ : G, D.weightedZeroMultiplicity 0 σ = 0) {γ : ℝ}
    (hγ : ¬ isPositiveType (D.weightedZeroMultiplicity γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ u0 T : ℝ, 0 < u0 → 0 ≤ T →
      ∑ t ∈ ({0, γ, -γ} : Finset ℝ),
          (correlationForm (D.weightedZeroMultiplicity t) (fun τ => truncFourier T (target γ ψ u0 T τ) t)).re ≤
        -(κ * logScaleBound u0 T ^ 2) + C * (logScaleBound u0 T + 1) := by
  rcases eq_or_ne γ 0 with rfl | hGammaNe7
  · have hθ : ∀ σ, starRingEnd ℂ (D.weightedZeroMultiplicity 0 σ) = D.weightedZeroMultiplicity 0 σ := fun σ => by
      have := value_neg_eq_conj D 0 σ
      rw [neg_zero] at this
      exact this.symm
    obtain ⟨x, hx1, hx⟩ := exists_real_negative_witness hθ hγ
    refine ⟨fun τ => (x τ : ℂ), fun τ => by simpa [Complex.norm_real] using hx1 τ,
      -(correlationForm (D.weightedZeroMultiplicity 0) (fun τ => (x τ : ℂ))).re, by linarith, 0, fun u0 T hu0 hT => ?_⟩
    have hS : ({0, 0, -0} : Finset ℝ) = {0} := by simp
    rw [hS, Finset.sum_singleton]
    have hF : (fun τ => truncFourier T (target 0 (fun τ => (x τ : ℂ)) u0 T τ) 0) =
        fun τ => (logScaleBound u0 T : ℂ) + ((logScaleBound u0 T : ℝ) : ℂ) * (x τ : ℂ) := by
      funext τ
      rw [target_transform_eq_shift_sum _ _ hu0 hT]
      simp only [add_zero, sub_zero, weightTransform_zero hu0 hT, Complex.conj_ofReal]
      ring
    rw [hF, correlationForm_const_add_of_sum_zero _ _ h0, correlationForm_real_smul, Complex.re_ofReal_mul]
    nlinarith
  · obtain ⟨φ, hφ1, hφ⟩ := exists_bounded_negative_witness hγ
    have hg : 0 < |γ| := abs_pos.2 hGammaNe7
    set n : ℝ := (Fintype.card G : ℝ) with hn
    set S0 : ℝ := ∑ σ : G, ‖D.weightedZeroMultiplicity 0 σ‖ with hS0
    set S1 : ℝ := ∑ σ : G, ‖D.weightedZeroMultiplicity γ σ‖ with hS1
    set negGammaNormSum : ℝ := ∑ σ : G, ‖D.weightedZeroMultiplicity (-γ) σ‖ with hS2
    set b : ℝ := 3 / |γ| with hb
    set twoDivAbsGamma : ℝ := 2 / |γ| with hNonneg6
    have hNNonneg : 0 ≤ n := Nat.cast_nonneg _
    have hSZeroNonneg : 0 ≤ S0 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have hSOneNonneg : 0 ≤ S1 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have hNegGammaNormSumNonneg : 0 ≤ negGammaNormSum := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have hbNonneg : 0 ≤ b := by positivity
    have hTwoDivAbsGammaNonneg : 0 ≤ twoDivAbsGamma := by positivity
    refine ⟨fun τ => starRingEnd ℂ (φ τ), fun τ => by simpa using hφ1 τ,
      -(correlationForm (D.weightedZeroMultiplicity γ) φ).re / 2, by linarith, S0 * (n * twoDivAbsGamma ^ 2) + (S1 + negGammaNormSum) * (n * (b + b ^ 2)),
      fun u0 T hu0 hT => ?_⟩
    set B : ℝ := logScaleBound u0 T with hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (norm_weightTransform_le_mass hu0 hT 0)
    have hNormLeTwoDivAbs : ∀ ξ : ℝ, ξ ≠ 0 → ‖weightTransform u0 T ξ‖ ≤ 2 / |ξ| := fun ξ hξ =>
      norm_weightTransform_le_two_div_abs hu0 hT hξ
    have hWeightedNormBounds : ∀ (τ : G) (ξ : ℝ), ξ ≠ 0 →
        ‖starRingEnd ℂ (φ τ) / 2 * weightTransform u0 T ξ‖ ≤ 1 / |ξ| ∧
          ‖φ τ / 2 * weightTransform u0 T ξ‖ ≤ 1 / |ξ| := by
      intro τ ξ hξ
      have h1 := hNormLeTwoDivAbs ξ hξ
      have h2 := hφ1 τ
      have hAbsXiPos : 0 < |ξ| := abs_pos.2 hξ
      have key : ‖φ τ‖ / 2 * ‖weightTransform u0 T ξ‖ ≤ 1 / |ξ| := by
        calc ‖φ τ‖ / 2 * ‖weightTransform u0 T ξ‖ ≤ 1 / 2 * (2 / |ξ|) :=
              mul_le_mul (by linarith) h1 (norm_nonneg _) (by norm_num)
          _ = 1 / |ξ| := by ring
      refine ⟨?_, ?_⟩ <;> simpa [norm_mul, Complex.norm_conj] using key
    have hAbsGammaAdd : |γ + γ| = 2 * |γ| := by rw [← two_mul, abs_mul, abs_two]
    have hAbsNegGammaSubGamma : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    have hReciprocalSumLeB : 2 / |γ| + 1 / (2 * |γ|) ≤ b := by
      rw [hb, div_add_div _ _ hg.ne' (by positivity), div_le_div_iff₀ (by positivity) hg]
      nlinarith
    have hne1 : (0 : ℝ) ∉ ({γ, -γ} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hGammaNe7 h.symm, fun h => hGammaNe7 (by linarith)⟩
    have hne2 : γ ∉ ({-γ} : Finset ℝ) := by
      simp only [Finset.mem_singleton]
      intro h
      exact hGammaNe7 (by linarith)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have e0 : (correlationForm (D.weightedZeroMultiplicity 0) (fun τ => truncFourier T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0)).re ≤ S0 * (n * twoDivAbsGamma ^ 2) := by
      have hF : (fun τ => truncFourier T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0) =
          fun τ => (B : ℂ) + (starRingEnd ℂ (φ τ) / 2 * weightTransform u0 T γ +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * weightTransform u0 T (-γ)) := by
        funext τ
        rw [target_transform_eq_shift_sum _ _ hu0 hT, weightTransform_zero hu0 hT, zero_add, zero_sub]
        ring
      rw [hF, correlationForm_const_add_of_sum_zero _ _ h0]
      refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_correlationForm_le _ _ ?_)
      intro τ
      rw [Complex.conj_conj]
      refine (norm_add_le _ _).trans ?_
      have h1 := (hWeightedNormBounds τ γ hGammaNe7).1
      have h2 := (hWeightedNormBounds τ (-γ) (neg_ne_zero.2 hGammaNe7)).2
      rw [abs_neg] at h2
      rw [hNonneg6]
      linarith [show 1 / |γ| + 1 / |γ| = 2 / |γ| by ring]
    have e1 : (correlationForm (D.weightedZeroMultiplicity γ) (fun τ => truncFourier T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ)).re ≤
        (B / 2) ^ 2 * (correlationForm (D.weightedZeroMultiplicity γ) φ).re + S1 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => truncFourier T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ) =
          fun τ => ((B / 2 : ℝ) : ℂ) * φ τ + (weightTransform u0 T γ +
            starRingEnd ℂ (φ τ) / 2 * weightTransform u0 T (γ + γ)) := by
        funext τ
        rw [target_transform_eq_shift_sum _ _ hu0 hT, sub_self, weightTransform_zero hu0 hT, Complex.conj_conj]
        push_cast
        ring
      rw [hF]
      refine (correlationForm_re_add_le _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := hNormLeTwoDivAbs γ hGammaNe7
        have h2 := (hWeightedNormBounds τ (γ + γ) (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hGammaNe7)).1
        rw [hAbsGammaAdd] at h2
        linarith
      · rw [correlationForm_real_smul, Complex.re_ofReal_mul]
    have e2 : (correlationForm (D.weightedZeroMultiplicity (-γ)) (fun τ => truncFourier T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ))).re ≤
        (B / 2) ^ 2 * (correlationForm (D.weightedZeroMultiplicity γ) φ).re + negGammaNormSum * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => truncFourier T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ)) =
          fun τ => ((B / 2 : ℝ) : ℂ) * starRingEnd ℂ (φ τ) + (weightTransform u0 T (-γ) +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * weightTransform u0 T (-γ - γ)) := by
        funext τ
        rw [target_transform_eq_shift_sum _ _ hu0 hT, neg_add_cancel, weightTransform_zero hu0 hT]
        push_cast
        ring
      rw [hF]
      refine (correlationForm_re_add_le _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          Complex.norm_conj]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := hNormLeTwoDivAbs (-γ) (neg_ne_zero.2 hGammaNe7)
        rw [abs_neg] at h1
        have h2 := (hWeightedNormBounds τ (-γ - γ) (by
          rw [show -γ - γ = -(2 * γ) by ring]; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero hGammaNe7))).2
        rw [Complex.conj_conj] at *
        rw [hAbsNegGammaSubGamma] at h2
        linarith
      · have hθ : D.weightedZeroMultiplicity (-γ) = fun σ => starRingEnd ℂ (D.weightedZeroMultiplicity γ σ) := funext (value_neg_eq_conj D γ)
        have hc : (correlationForm (D.weightedZeroMultiplicity (-γ)) (fun τ => starRingEnd ℂ (φ τ))).re =
            (correlationForm (D.weightedZeroMultiplicity γ) φ).re := by
          rw [hθ, correlationForm_conj, Complex.conj_re]
        rw [correlationForm_real_smul, Complex.re_ofReal_mul, hc]
    have hProductBNonneg : 0 ≤ B * b := mul_nonneg hB0 hbNonneg
    have t1 : 0 ≤ S0 * (n * twoDivAbsGamma ^ 2) * B := by positivity
    have t2 : 0 ≤ (S1 + negGammaNormSum) * (n * (b + b ^ 2 * B)) := by positivity
    nlinarith

end ZetaTheory.SpectralPositivity
