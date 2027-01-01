import Ising.PaperII.Moments.Tori.Weak
import Ising.PaperII.Pressure.LeeYang.Definitions

/-!
# Stage P2H, part 4: the distribution of the Lee–Yang zeros on the full circle

Section 7.2 of Paper II, `sections/07-yang-lee.tex`, lines 153-163; audit entry S7.19.

The zeros `r_j(y)` of `Q_V(·, y)`, `y = e^{-4K}`, are the multiset `exAH_zeros L K`; they lie on the
unit circle for `K ≥ 0`. The limiting measure `ν_y` on `[0, 1]` is the library's `exAH_nu K`, the
weak limit of the folded counting measures (`exAH_nu_tendsto_seq`).

`p2H_unfold φ λ = (φ(e^{2i arccos √λ}) + φ(e^{-2i arccos √λ}))/2` is the function under the
integral sign of the paper's formula, for a test function `φ` on the circle.
-/

open Filter Topology MeasureTheory

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The function `λ ↦ (φ(e^{2i arccos √λ}) + φ(e^{-2i arccos √λ}))/2` attached to a test function
`φ` on the unit circle. -/
def p2H_unfold (φ : ℂ → ℂ) (l : ℝ) : ℂ :=
  (φ (Complex.exp (2 * Complex.I * (Real.arccos (Real.sqrt l) : ℂ))) +
    φ (Complex.exp (-2 * Complex.I * (Real.arccos (Real.sqrt l) : ℂ)))) / 2

/-- "The integrand is continuous even at the two endpoints" (`07`, lines 161-163): for `φ`
continuous on the unit circle, `p2H_unfold φ` is continuous (on all of `ℝ`; its values outside
`[0, 1]` are the boundary values), and at the endpoints the two conjugate points coincide:
`p2H_unfold φ 0 = φ(-1)`, `p2H_unfold φ 1 = φ(1)`. -/
theorem p2H_unfold_continuous (φ : ℂ → ℂ) (hφ : ContinuousOn φ (Metric.sphere 0 1)) :
    Continuous (p2H_unfold φ) ∧ p2H_unfold φ 0 = φ (-1) ∧ p2H_unfold φ 1 = φ 1 := by
  have hmem : ∀ (c : ℝ) (l : ℝ), Complex.exp (c * Complex.I *
      (Real.arccos (Real.sqrt l) : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by
    intro c l
    rw [mem_sphere_zero_iff_norm, show (c : ℂ) * Complex.I * (Real.arccos (Real.sqrt l) : ℂ) =
      ((c * Real.arccos (Real.sqrt l) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hcont : ∀ c : ℝ, Continuous fun l : ℝ ↦
      φ (Complex.exp (c * Complex.I * (Real.arccos (Real.sqrt l) : ℂ))) := by
    intro c
    refine hφ.comp_continuous ?_ (hmem c)
    have h1 : Continuous fun l : ℝ ↦ Real.arccos (Real.sqrt l) :=
      Real.continuous_arccos.comp Real.continuous_sqrt
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hcont 2
    have h2 := hcont (-2)
    push_cast at h1 h2
    exact (h1.add h2).div_const 2
  · rw [p2H_unfold, Real.sqrt_zero, Real.arccos_zero]
    have h1 : (2 : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      ring
    have h2 : (-2 : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h1, h2, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    ring
  · rw [p2H_unfold, Real.sqrt_one, Real.arccos_one, Complex.ofReal_zero, mul_zero, mul_zero,
      Complex.exp_zero]
    ring

/-- A point `z` of the unit circle and its conjugate are `e^{±2i arccos √λ}` with
`λ = cos²(θ/2)` the folded point: the average of `φ` over the pair is `p2H_unfold φ λ`. -/
theorem p2H_unfold_fold (φ : ℂ → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    (φ z + φ ((starRingEnd ℂ) z)) / 2 = p2H_unfold φ (exAH_fold z) := by
  have hz2 : Complex.exp (z.arg * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at h
  have hconj : (starRingEnd ℂ) z = Complex.exp (-(z.arg * Complex.I)) := by
    conv_lhs => rw [← hz2]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hfold : exAH_fold z = Real.cos (z.arg / 2) ^ 2 := by
    conv_lhs => rw [← hz2]
    exact exAH_fold_exp _
  have hlow := Complex.neg_pi_lt_arg z
  have hup := Complex.arg_le_pi z
  have hcos : 0 ≤ Real.cos (z.arg / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [p2H_unfold, hfold, Real.sqrt_sq hcos]
  rcases le_total 0 z.arg with h0 | h0
  · rw [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos]),
      show (2 : ℂ) * Complex.I * ((z.arg / 2 : ℝ) : ℂ) = z.arg * Complex.I by push_cast; ring,
      show (-2 : ℂ) * Complex.I * ((z.arg / 2 : ℝ) : ℂ) = -(z.arg * Complex.I) by
        push_cast; ring, hz2, ← hconj]
  · rw [← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos]),
      show (2 : ℂ) * Complex.I * ((-(z.arg / 2) : ℝ) : ℂ) = -(z.arg * Complex.I) by
        push_cast; ring,
      show (-2 : ℂ) * Complex.I * ((-(z.arg / 2) : ℝ) : ℂ) = z.arg * Complex.I by
        push_cast; ring, hz2, ← hconj, add_comm]

/-- Integrals of complex functions against a finite sum of Dirac masses. -/
theorem p2H_dirac_sum_integral (s : Multiset ℝ) (f : ℝ → ℂ) :
    Integrable f (s.map Measure.dirac).sum ∧
      ∫ x, f x ∂(s.map Measure.dirac).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have ha : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
    exact ⟨ha.add_measure ih.1, by rw [integral_add_measure ha ih.1, integral_dirac, ih.2]⟩

/-- Integrals of complex functions against `ν_{V,y}` are averages over the folded zeros. -/
theorem p2H_integral_nuL (L : ℕ) [NeZero L] (K : ℝ) (f : ℝ → ℂ) :
    ∫ t, f t ∂(exAH_nuL L K) =
      ((exAH_zeros L K).map fun ζ ↦ f (exAH_fold ζ)).sum / (L : ℂ) ^ 3 := by
  rw [exAH_nuL_eq, integral_smul_measure, (p2H_dirac_sum_integral _ f).2, Multiset.map_map]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, Function.comp_def]
  rw [Complex.real_smul, div_eq_inv_mul]
  push_cast
  rfl

/-- "Averaging over each conjugate pair preserves the finite sum" (`07`, lines 160-161): for
`K ≥ 0`, every side `L ≥ 1` and every function `φ`,
`V⁻¹ Σ_j φ(r_j) = V⁻¹ Σ_j (φ(e^{2i arccos √λ_j}) + φ(e^{-2i arccos √λ_j}))/2`, and this is the
integral of `p2H_unfold φ` against the folded counting measure `ν_{V,y}`. -/
theorem p2H_zero_average (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (φ : ℂ → ℂ) :
    ((exAH_zeros L K).map φ).sum / (L : ℂ) ^ 3 =
        ((exAH_zeros L K).map fun r ↦ p2H_unfold φ (exAH_fold r)).sum / (L : ℂ) ^ 3 ∧
      ((exAH_zeros L K).map φ).sum / (L : ℂ) ^ 3 =
        ∫ l, p2H_unfold φ l ∂(exAH_nuL L K) := by
  have h1 : ((exAH_zeros L K).map φ).sum =
      ((exAH_zeros L K).map fun r ↦ p2H_unfold φ (exAH_fold r)).sum := by
    have h2 : ((exAH_zeros L K).map fun r ↦ φ ((starRingEnd ℂ) r)).sum =
        ((exAH_zeros L K).map φ).sum := by
      conv_rhs => rw [← exAH_zeros_conj L K, Multiset.map_map]
      rfl
    have h3 : ((exAH_zeros L K).map fun r ↦ p2H_unfold φ (exAH_fold r)) =
        (exAH_zeros L K).map fun r ↦ (φ r + φ ((starRingEnd ℂ) r)) / 2 :=
      Multiset.map_congr rfl fun r hr ↦
        (p2H_unfold_fold φ r (exAH_zeros_norm L K hK r hr)).symm
    rw [h3, Multiset.sum_map_div, Multiset.sum_map_add, h2]
    ring
  rw [p2H_integral_nuL, h1]
  exact ⟨rfl, rfl⟩

/-- For `φ` continuous on the unit circle, `p2H_unfold φ` is bounded. -/
theorem p2H_unfold_bounded (φ : ℂ → ℂ) (hφ : ContinuousOn φ (Metric.sphere 0 1)) :
    ∃ M : ℝ, ∀ l : ℝ, ‖p2H_unfold φ l‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hφ
  have hmem : ∀ (c : ℝ) (l : ℝ), Complex.exp (c * Complex.I *
      (Real.arccos (Real.sqrt l) : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by
    intro c l
    rw [mem_sphere_zero_iff_norm, show (c : ℂ) * Complex.I * (Real.arccos (Real.sqrt l) : ℂ) =
      ((c * Real.arccos (Real.sqrt l) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  refine ⟨M, fun l ↦ ?_⟩
  have h1 := hM _ (hmem 2 l)
  have h2 := hM _ (hmem (-2) l)
  push_cast at h1 h2
  rw [p2H_unfold, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The measure `ν_y` is carried by `[0, 1]`: integrals against it are integrals over `[0, 1]`. -/
theorem p2H_nu_restrict (K : ℝ) : (exAH_nu K).restrict (Set.Icc 0 1) = exAH_nu K := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  exact exAH_nu_support K

/-- **Audit S7.19, the full circle distribution, along any sequence of sides tending to
infinity.** For `K ≥ 0` (`0 < y ≤ 1`) and `φ` continuous on the unit circle,
`lim V⁻¹ Σ_j φ(r_j) = ∫_{[0,1]} (φ(e^{2i arccos √λ}) + φ(e^{-2i arccos √λ}))/2 dν_y(λ)`. -/
theorem p2H_circle_distribution_seq (K : ℝ) (hK : 0 ≤ K) (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (Metric.sphere 0 1)) (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)]
    (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun j ↦ ((exAH_zeros (ℓ j) K).map φ).sum / (ℓ j : ℂ) ^ 3) atTop
      (𝓝 (∫ l in Set.Icc (0 : ℝ) 1, p2H_unfold φ l ∂(exAH_nu K))) := by
  obtain ⟨M, hM⟩ := p2H_unfold_bounded φ hφ
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1
    (exAH_nu_tendsto_seq K hK ℓ hℓ) (BoundedContinuousFunction.ofNormedAddCommGroup
      (p2H_unfold φ) (p2H_unfold_continuous φ hφ).1 M hM)
  rw [p2H_nu_restrict]
  exact h.congr fun j ↦ (p2H_zero_average (ℓ j) K hK φ).2.symm

/-- **Audit S7.19, the full circle distribution** (`07`, lines 153-163), `L → ∞`: for `K ≥ 0`
and `φ` continuous on the unit circle,
`lim_{L → ∞} V⁻¹ Σ_j φ(r_j) = ∫_{[0,1]} (φ(e^{2i arccos √λ}) + φ(e^{-2i arccos √λ}))/2 dν_y(λ)`
(the side is written `L + 1`). -/
theorem p2H_circle_distribution (K : ℝ) (hK : 0 ≤ K) (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (Metric.sphere 0 1)) :
    Tendsto (fun L : ℕ ↦ ((exAH_zeros (L + 1) K).map φ).sum / ((L + 1 : ℕ) : ℂ) ^ 3) atTop
      (𝓝 (∫ l in Set.Icc (0 : ℝ) 1,
        (φ (Complex.exp (2 * Complex.I * (Real.arccos (Real.sqrt l) : ℂ))) +
          φ (Complex.exp (-2 * Complex.I * (Real.arccos (Real.sqrt l) : ℂ)))) / 2
        ∂(exAH_nu K))) := by
  exact p2H_circle_distribution_seq K hK φ hφ (fun L ↦ L + 1) (tendsto_add_atTop_nat 1)

/-- **The limit distribution is the Lee–Yang measure on the circle.** For `K ≥ 0` and `φ`
continuous on the unit circle, `V⁻¹ Σ_j φ(r_j) → ∫ φ dμ_y`, where `μ_y = exAH_mu K` is the
library's inversion-invariant probability measure on the circle, whose image under the fold is
`ν_y`: the normalized counting measures of the zeros converge weakly to `μ_y`. -/
theorem p2H_circle_weak (K : ℝ) (hK : 0 ≤ K) (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (Metric.sphere 0 1)) :
    ∫ z : Circle, φ (z : ℂ) ∂(exAH_mu K) = ∫ l in Set.Icc (0 : ℝ) 1, p2H_unfold φ l ∂(exAH_nu K) ∧
      Tendsto (fun L : ℕ ↦ ((exAH_zeros (L + 1) K).map φ).sum / ((L + 1 : ℕ) : ℂ) ^ 3) atTop
        (𝓝 (∫ z : Circle, φ (z : ℂ) ∂(exAH_mu K))) := by
  have hint : ∫ z : Circle, φ (z : ℂ) ∂(exAH_mu K) =
      ∫ l in Set.Icc (0 : ℝ) 1, p2H_unfold φ l ∂(exAH_nu K) := by
    obtain ⟨hprob, hinv, -⟩ := exAH_mu_spec K hK
    have hc : Continuous fun z : Circle ↦ φ (z : ℂ) :=
      hφ.comp_continuous continuous_subtypeVal fun z ↦ by simp
    have hci : Continuous fun z : Circle ↦ φ ((z⁻¹ : Circle) : ℂ) := hc.comp continuous_inv
    have hbdd : ∀ f : Circle → ℂ, Continuous f → Integrable f (exAH_mu K) := fun f hf ↦
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have h1 : ∫ z : Circle, φ ((z⁻¹ : Circle) : ℂ) ∂(exAH_mu K) =
        ∫ z : Circle, φ (z : ℂ) ∂(exAH_mu K) := by
      conv_rhs => rw [← hinv]
      rw [integral_map (by fun_prop) hc.aestronglyMeasurable]
    rw [p2H_nu_restrict, exAH_nu, integral_map exAH_foldCircle_continuous.aemeasurable
      (p2H_unfold_continuous φ hφ).1.aestronglyMeasurable]
    have h2 : ∀ z : Circle, p2H_unfold φ ((1 + (z : ℂ).re) / 2) =
        (φ (z : ℂ) + φ ((z⁻¹ : Circle) : ℂ)) / 2 := by
      intro z
      rw [Circle.coe_inv_eq_conj]
      exact (p2H_unfold_fold φ z (Circle.norm_coe z)).symm
    simp only [h2]
    rw [integral_div, integral_add (hbdd _ hc) (hbdd _ hci), h1]
    ring
  refine ⟨hint, ?_⟩
  rw [hint]
  exact p2H_circle_distribution K hK φ hφ

end

end Ising3D
