import Ising.PaperII.Arithmetic.TraceFormula.Galois
import Ising.PaperII.Pressure.LeeYang.Magnetization
import Ising.PaperII.Pressure.LeeYang.Pressure
import Ising.PaperII.Arithmetic.CyclotomicNorms.Cyclo
import Ising.PaperII.Arithmetic.CyclotomicNorms.Norm
import Ising.PaperII.Pressure.Uniqueness.Coefficients
import Ising.PaperII.Pressure.Uniqueness.Germ
import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment

set_option autoImplicit false

/-!
# Paper II: sub-clauses of sections 3-6 found by the exhaustive comparison

Statements and proofs by the independent auditor of 2026-12-16, who compared every clause of the
paper with the library. Each docstring names the passage.
-/

open Polynomial Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

/-- (Section 6, l.331-333, S6.43) for admissible F the m-th Fourier coefficient of Re M_F on |t| = r
is -m r^m [t^m]F for m ≥ 1, and the mean of Re M_F on |t| = r is one. -/
theorem p2Y_fourier_coefficients {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) {r : ℝ}
    (hr0 : 0 < r)
    (hr1 : r < 1) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (hfScalarMag F (r * Complex.exp (θ * Complex.I))).re) /
        (2 * Real.pi) = 1 ∧
      ∀ m : ℕ, 1 ≤ m →
        (∫ θ in (0 : ℝ)..2 * Real.pi,
          ((hfScalarMag F (r * Complex.exp (θ * Complex.I))).re : ℂ) *
            Complex.exp (-(m * θ * Complex.I))) / (2 * Real.pi) =
          -(m * r ^ m * (iteratedDeriv m F 0 / (m.factorial : ℂ))) := by
  have hcm : ∀ θ : ℝ, (r : ℂ) * Complex.exp (θ * Complex.I) = circleMap 0 r θ := fun θ ↦ by
    rw [circleMap, zero_add]
  simp only [hcm]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have main : ∀ k : ℕ, ∫ θ in (0 : ℝ)..2 * Real.pi,
      ((2 * (hfScalarMag F (circleMap 0 r θ)).re : ℝ) : ℂ) * ((circleMap 0 r θ)⁻¹) ^ (k + 1) =
        -(4 * Real.pi) * (iteratedDeriv (k + 1) F 0 / (k.factorial : ℂ)) := by
    intro k
    have hgd : DifferentiableOn ℂ (hfScalarMag F) (ball 0 1) := hfScalarMag_differentiableOn hF
    have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
    have hFd' : DifferentiableOn ℂ (deriv F) (ball 0 1) := hF.deriv isOpen_ball
    have hz_mem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦
      hsub (sphere_subset_closedBall (circleMap_mem_sphere 0 hr0.le θ))
    have hz_ne : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ ↦ circleMap_ne_center hr0.ne'
    have hz_norm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
      rw [norm_circleMap_zero, abs_of_pos hr0]
    have hzc : Continuous fun θ : ℝ ↦ circleMap 0 r θ := continuous_circleMap 0 r
    have hzic : Continuous fun θ : ℝ ↦ (circleMap 0 r θ)⁻¹ := hzc.inv₀ hz_ne
    have hgc : Continuous fun θ : ℝ ↦ hfScalarMag F (circleMap 0 r θ) :=
      hgd.continuousOn.comp_continuous hzc hz_mem
    have hFc : Continuous fun θ : ℝ ↦ deriv F (circleMap 0 r θ) :=
      hFd'.continuousOn.comp_continuous hzc hz_mem
    have hsph : ∀ z : ℂ, z ∈ sphere (0 : ℂ) r → z ≠ 0 := fun z hz ↦
      ne_of_mem_sphere hz hr0.ne'
    have hc1 : Continuous fun θ : ℝ ↦ ((circleMap 0 r θ)⁻¹) ^ (k + 1) := hzic.pow _
    have hc2 : Continuous fun θ : ℝ ↦
        2 * (((circleMap 0 r θ)⁻¹) ^ k * deriv F (circleMap 0 r θ)) :=
      continuous_const.mul ((hzic.pow _).mul hFc)
    have hc3 : Continuous fun θ : ℝ ↦
        hfScalarMag F (circleMap 0 r θ) * ((circleMap 0 r θ)⁻¹) ^ (k + 1) := hgc.mul hc1
    have hc4 : Continuous fun θ : ℝ ↦ (starRingEnd ℂ) (hfScalarMag F (circleMap 0 r θ)) *
        ((circleMap 0 r θ)⁻¹) ^ (k + 1) := (Complex.continuous_conj.comp hgc).mul hc1
    -- (A1)
    have hA1 : ∫ θ in (0 : ℝ)..2 * Real.pi, hfScalarMag F (circleMap 0 r θ) = 2 * Real.pi := by
      have h := DifferentiableOn.circleIntegral_sub_inv_smul (hgd.mono hsub) (mem_ball_self hr0)
      have h' : circleIntegral (fun z ↦ z⁻¹ * hfScalarMag F z) 0 r = 2 * Real.pi * Complex.I := by
        simpa [hfScalarMag_zero] using h
      rw [p2D_circleIntegral_inv_mul _ hr0.ne'] at h'
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [h']
      ring
    -- (A2)
    have hA2 : ∫ θ in (0 : ℝ)..2 * Real.pi,
        hfScalarMag F (circleMap 0 r θ) * (circleMap 0 r θ) ^ (k + 1) = 0 := by
      have hd : DiffContOnCl ℂ (fun z : ℂ ↦ hfScalarMag F z * z ^ k) (ball 0 r) :=
        DifferentiableOn.diffContOnCl_ball (U := ball 0 1)
          (hgd.mul (differentiable_id.pow k).differentiableOn) hsub
      have h := hd.circleIntegral_eq_zero hr0.le
      have hcongr : circleIntegral (fun z ↦ z⁻¹ * (hfScalarMag F z * z ^ (k + 1))) 0 r =
          circleIntegral (fun z : ℂ ↦ hfScalarMag F z * z ^ k) 0 r := by
        refine circleIntegral.integral_congr hr0.le fun z hz ↦ ?_
        have hz0 : z ≠ 0 := hsph z hz
        show z⁻¹ * (hfScalarMag F z * z ^ (k + 1)) = hfScalarMag F z * z ^ k
        rw [pow_succ]
        field_simp
      rw [h, p2D_circleIntegral_inv_mul _ hr0.ne'] at hcongr
      exact (mul_eq_zero.mp hcongr).resolve_left Complex.I_ne_zero
    -- (A3a)
    have hA3a : ∫ θ in (0 : ℝ)..2 * Real.pi, ((circleMap 0 r θ)⁻¹) ^ (k + 1) = 0 := by
      have hZ := circleIntegral.integral_sub_zpow_of_ne (n := -((k : ℤ) + 2)) (by omega)
        (0 : ℂ) 0 r
      have hcongr : circleIntegral (fun z ↦ z⁻¹ * (z⁻¹) ^ (k + 1)) 0 r =
          circleIntegral (fun z : ℂ ↦ (z - 0) ^ (-((k : ℤ) + 2))) 0 r := by
        refine circleIntegral.integral_congr hr0.le fun z hz ↦ ?_
        show z⁻¹ * (z⁻¹) ^ (k + 1) = (z - 0) ^ (-((k : ℤ) + 2))
        rw [sub_zero, zpow_neg, ← pow_succ', inv_pow]
        congr 1
      rw [hZ, p2D_circleIntegral_inv_mul _ hr0.ne'] at hcongr
      exact (mul_eq_zero.mp hcongr).resolve_left Complex.I_ne_zero
    -- (A3b)
    have hA3b : ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((circleMap 0 r θ)⁻¹) ^ k * deriv F (circleMap 0 r θ) =
          2 * Real.pi * (iteratedDeriv (k + 1) F 0 / (k.factorial : ℂ)) := by
      have hC := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr0 k
        (hFd'.mono hsub)
      have hcongr : circleIntegral (fun z ↦ z⁻¹ * ((z⁻¹) ^ k * deriv F z)) 0 r =
          circleIntegral (fun z : ℂ ↦ (1 / (z - 0) ^ (k + 1)) • deriv F z) 0 r := by
        refine circleIntegral.integral_congr hr0.le fun z hz ↦ ?_
        show z⁻¹ * ((z⁻¹) ^ k * deriv F z) = (1 / (z - 0) ^ (k + 1)) • deriv F z
        rw [sub_zero, smul_eq_mul, one_div, ← inv_pow, pow_succ']
        ring
      rw [hC, p2D_circleIntegral_inv_mul _ hr0.ne', ← iteratedDeriv_succ'] at hcongr
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [hcongr, smul_eq_mul]
      ring
    -- (A3)
    have hA3 : ∫ θ in (0 : ℝ)..2 * Real.pi,
        hfScalarMag F (circleMap 0 r θ) * ((circleMap 0 r θ)⁻¹) ^ (k + 1) =
          -(4 * Real.pi) * (iteratedDeriv (k + 1) F 0 / (k.factorial : ℂ)) := by
      have hfun : (fun θ : ℝ ↦ hfScalarMag F (circleMap 0 r θ) * ((circleMap 0 r θ)⁻¹) ^ (k + 1)) =
          fun θ : ℝ ↦ ((circleMap 0 r θ)⁻¹) ^ (k + 1) -
            2 * (((circleMap 0 r θ)⁻¹) ^ k * deriv F (circleMap 0 r θ)) := by
        funext θ
        have h1 : circleMap 0 r θ * (circleMap 0 r θ)⁻¹ = 1 := mul_inv_cancel₀ (hz_ne θ)
        unfold hfScalarMag
        linear_combination (-2 * deriv F (circleMap 0 r θ) * ((circleMap 0 r θ)⁻¹) ^ k) * h1
      rw [hfun, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hA3a, hA3b]
      ring
    -- conj part
    have hA4 : ∫ θ in (0 : ℝ)..2 * Real.pi,
        (starRingEnd ℂ) (hfScalarMag F (circleMap 0 r θ)) *
          ((circleMap 0 r θ)⁻¹) ^ (k + 1) = 0 := by
      have hfun : (fun θ : ℝ ↦ (starRingEnd ℂ) (hfScalarMag F (circleMap 0 r θ)) *
          ((circleMap 0 r θ)⁻¹) ^ (k + 1)) =
          fun θ : ℝ ↦ (((r : ℂ) ^ 2) ^ (k + 1))⁻¹ * Complex.conjLIE.toLinearIsometry
            (hfScalarMag F (circleMap 0 r θ) * (circleMap 0 r θ) ^ (k + 1)) := by
        funext θ
        have hconj : (starRingEnd ℂ) (circleMap 0 r θ) = (r : ℂ) ^ 2 * (circleMap 0 r θ)⁻¹ := by
          have h := Complex.mul_conj (circleMap 0 r θ)
          rw [Complex.normSq_eq_norm_sq, hz_norm θ] at h
          rw [eq_mul_inv_iff_mul_eq₀ (hz_ne θ), mul_comm, h]
          push_cast
          ring
        have hr2 : ((r : ℂ) ^ 2) ^ (k + 1) ≠ 0 := by
          have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
          positivity
        show _ = (((r : ℂ) ^ 2) ^ (k + 1))⁻¹ * (starRingEnd ℂ)
          (hfScalarMag F (circleMap 0 r θ) * (circleMap 0 r θ) ^ (k + 1))
        rw [map_mul, map_pow, hconj, mul_pow]
        field_simp
      rw [hfun, intervalIntegral.integral_const_mul,
        LinearIsometry.intervalIntegral_comp_comm, hA2, map_zero, mul_zero]
    -- the real part
    have hsum : ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((2 * (hfScalarMag F (circleMap 0 r θ)).re : ℝ) : ℂ) * ((circleMap 0 r θ)⁻¹) ^ (k + 1) =
          -(4 * Real.pi) * (iteratedDeriv (k + 1) F 0 / (k.factorial : ℂ)) := by
      have hfun : (fun θ : ℝ ↦ ((2 * (hfScalarMag F (circleMap 0 r θ)).re : ℝ) : ℂ) *
          ((circleMap 0 r θ)⁻¹) ^ (k + 1)) =
          fun θ : ℝ ↦ hfScalarMag F (circleMap 0 r θ) * ((circleMap 0 r θ)⁻¹) ^ (k + 1) +
            (starRingEnd ℂ) (hfScalarMag F (circleMap 0 r θ)) *
              ((circleMap 0 r θ)⁻¹) ^ (k + 1) := by
        funext θ
        rw [← Complex.add_conj]
        ring
      rw [hfun, intervalIntegral.integral_add (hc3.intervalIntegrable _ _)
        (hc4.intervalIntegrable _ _), hA3, hA4, add_zero]
    exact hsum
  constructor
  · have hgd : DifferentiableOn ℂ (hfScalarMag F) (ball 0 1) := hfScalarMag_differentiableOn hF
    have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
    have hz_mem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦
      hsub (sphere_subset_closedBall (circleMap_mem_sphere 0 hr0.le θ))
    have hgc : Continuous fun θ : ℝ ↦ hfScalarMag F (circleMap 0 r θ) :=
      hgd.continuousOn.comp_continuous (continuous_circleMap 0 r) hz_mem
    have hA1 : ∫ θ in (0 : ℝ)..2 * Real.pi, hfScalarMag F (circleMap 0 r θ) = 2 * Real.pi := by
      have h := DifferentiableOn.circleIntegral_sub_inv_smul (hgd.mono hsub) (mem_ball_self hr0)
      have h' : circleIntegral (fun z ↦ z⁻¹ * hfScalarMag F z) 0 r =
          2 * Real.pi * Complex.I := by
        simpa [hfScalarMag_zero] using h
      rw [p2D_circleIntegral_inv_mul _ hr0.ne'] at h'
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [h']
      ring
    have h := intervalIntegral.intervalIntegral_re (𝕜 := ℂ)
      (hgc.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    have h' : ∫ θ in (0 : ℝ)..2 * Real.pi, (hfScalarMag F (circleMap 0 r θ)).re =
        (∫ θ in (0 : ℝ)..2 * Real.pi, hfScalarMag F (circleMap 0 r θ)).re := h
    rw [h', hA1]
    norm_cast
    exact div_self hpi
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    have hfun : (fun θ : ℝ ↦ ((hfScalarMag F (circleMap 0 r θ)).re : ℂ) *
        Complex.exp (-(((k + 1 : ℕ) : ℂ) * θ * Complex.I))) =
        fun θ : ℝ ↦ ((r : ℂ) ^ (k + 1) / 2) *
          (((2 * (hfScalarMag F (circleMap 0 r θ)).re : ℝ) : ℂ) *
            ((circleMap 0 r θ)⁻¹) ^ (k + 1)) := by
      funext θ
      have h1 : Complex.exp (-(((k + 1 : ℕ) : ℂ) * θ * Complex.I)) =
          (r : ℂ) ^ (k + 1) * ((circleMap 0 r θ)⁻¹) ^ (k + 1) := by
        rw [circleMap, zero_add, mul_inv, mul_pow, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hrc, one_pow, one_mul, ← Complex.exp_neg, ← Complex.exp_natCast_mul]
        congr 1
        ring
      rw [h1]
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_const_mul, main k, Nat.factorial_succ]
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hk2 : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring

/-- (Section 4, l.603-608, S4.62) for 0 < w < 1 the polynomial Q_V/(1+t)^V is positive, so its real
logarithm is analytic on this interval (here on [0,1]); the majorant w^n/(2n) is summable. -/
theorem p2Y_log_analytic (L : ℕ) [NeZero L] (K : ℝ) :
    (∀ w ∈ Set.Icc (0 : ℝ) 1, 0 < (p2E_WF L (exAE_y K)).eval (w / 4)) ∧
      AnalyticOnNhd ℝ (fun w : ℝ ↦ Real.log ((p2E_WF L (exAE_y K)).eval (w / 4)))
        (Set.Icc 0 1) ∧
      (∀ h : ℝ, (p2E_WF L (exAE_y K)).eval (1 / Real.cosh h ^ 2 / 4) =
        (exAH_QR L K).eval (Real.exp (-2 * h)) / (1 + Real.exp (-2 * h)) ^ (L ^ 3)) ∧
      ∀ w : ℝ, |w| < 1 → Summable fun n : ℕ ↦ w ^ (n + 1) / (2 * ((n : ℝ) + 1)) := by
  have hpos : ∀ w ∈ Set.Icc (0 : ℝ) 1, 0 < (p2E_WF L (exAE_y K)).eval (w / 4) :=
    fun w hw ↦ p2E_W_eval_pos L K w hw.1 hw.2
  refine ⟨hpos, fun w hw ↦ ?_, fun h ↦ ?_, fun w hw ↦ ?_⟩
  · have hp : AnalyticAt ℝ (fun w : ℝ ↦ (p2E_WF L (exAE_y K)).eval (w / 4)) w := by
      have h1 : AnalyticAt ℝ (fun w : ℝ ↦ w / 4) w := by fun_prop
      exact h1.aeval_polynomial (p2E_WF L (exAE_y K))
    exact hp.log (hpos w hw)
  · have ht1 : (0 : ℝ) < 1 + Real.exp (-2 * h) := by positivity
    have hQ := p2E_QF_eq_W L (exAE_y K) (Real.exp (-2 * h)) ht1.ne'
    have hs : Real.exp (-2 * h) / (1 + Real.exp (-2 * h)) ^ 2 = 1 / Real.cosh h ^ 2 / 4 := by
      have he : Real.exp (-2 * h) = Real.exp (-h) ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have hi : Real.exp h * Real.exp (-h) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hc : 0 < Real.exp h + Real.exp (-h) := by positivity
      have h3 : 1 + Real.exp (-h) ^ 2 = Real.exp (-h) * (Real.exp h + Real.exp (-h)) := by
        linear_combination -hi
      rw [he, Real.cosh_eq, h3]
      have := Real.exp_pos (-h)
      field_simp
      ring
    rw [p2E_QF_real, hs] at hQ
    rw [hQ, mul_div_cancel_left₀ _ (pow_pos ht1 _).ne']
  · have hg : Summable fun n : ℕ ↦ |w| ^ n :=
      summable_geometric_of_lt_one (abs_nonneg w) hw
    refine Summable.of_norm_bounded hg fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n + 1)),
      div_le_iff₀ (by positivity), pow_succ]
    have h0 : 0 ≤ |w| ^ n := by positivity
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_nonneg h0 hn, mul_le_of_le_one_right h0 hw.le]

/-- (Section 3, l.136-138, S3.12) an element of L_G annihilated by the single derivation δ_v is
independent of z_v: it lies in k(z_w : w ≠ v) (characteristic zero). -/
theorem p2Y_constant_one_variable {k : Type*} [Field k] [CharZero k] {Λ : Type*} (v : Λ)
    (x : p2A_L k Λ)
    (hx : p2A_delta k v x = 0) :
    x ∈ IntermediateField.adjoin k (p2A_z k '' {w : Λ | w ≠ v}) := by
  classical
  set A := IntermediateField.adjoin k (p2A_z k '' {w : Λ | w ≠ v}) with hA
  have hinj := IsFractionRing.injective (MvPolynomial Λ k) (p2A_L k Λ)
  -- a polynomial homogeneous of degree `c` in `X_v` is `z_v ^ c` times an element of `A`
  have hhom : ∀ (c : ℕ) (p : MvPolynomial Λ k), (∀ l ∈ p.support, l v = c) →
      ∃ a ∈ A, algebraMap (MvPolynomial Λ k) (p2A_L k Λ) p = p2A_z k v ^ c * a := by
    intro c p hp
    have hmon : ∀ l ∈ p.support, ∃ a ∈ A, algebraMap (MvPolynomial Λ k) (p2A_L k Λ)
        (MvPolynomial.monomial l (p.coeff l)) = p2A_z k v ^ c * a := by
      intro l hl
      refine ⟨algebraMap (MvPolynomial Λ k) (p2A_L k Λ)
        (MvPolynomial.monomial (l.erase v) (p.coeff l)), ?_, ?_⟩
      · rw [MvPolynomial.monomial_eq, map_mul]
        refine A.mul_mem ?_ ?_
        · rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
          exact A.algebraMap_mem _
        · rw [Finsupp.prod, map_prod]
          refine A.prod_mem fun w hw ↦ ?_
          rw [map_pow]
          refine pow_mem (show p2A_z k w ∈ A from
            IntermediateField.subset_adjoin _ _ ⟨w, ?_, rfl⟩) _
          rw [Finsupp.support_erase, Finset.mem_erase] at hw
          exact hw.1
      · have h1 : l = Finsupp.single v c + l.erase v := by
          rw [← hp l hl, Finsupp.single_add_erase]
        have h2 : MvPolynomial.monomial l (p.coeff l) = MvPolynomial.monomial
            (Finsupp.single v c) 1 * MvPolynomial.monomial (l.erase v) (p.coeff l) := by
          rw [MvPolynomial.monomial_mul_monomial, one_mul, ← h1]
        rw [h2, map_mul]
        congr 1
        rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
        rfl
    choose! a ha using hmon
    refine ⟨∑ l ∈ p.support, a l, A.sum_mem fun l hl ↦ (ha l hl).1, ?_⟩
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl ↦ (ha l hl).2
  have key : ∀ (n : ℕ) (s p : MvPolynomial Λ k), s.support.card + p.support.card = n → s ≠ 0 →
      x * algebraMap (MvPolynomial Λ k) (p2A_L k Λ) s =
        algebraMap (MvPolynomial Λ k) (p2A_L k Λ) p → x ∈ A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s p hn hs hxs
    obtain ⟨m, hm⟩ : ∃ m, m ∈ s.support := by
      by_contra h
      push Not at h
      exact hs (MvPolynomial.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem h))
    by_cases hT : ∀ l, (l ∈ s.support ∨ l ∈ p.support) → l v = m v
    · obtain ⟨a, ha, has⟩ := hhom (m v) s fun l hl ↦ hT l (Or.inl hl)
      obtain ⟨b, hb, hbp⟩ := hhom (m v) p fun l hl ↦ hT l (Or.inr hl)
      have hs0 : algebraMap (MvPolynomial Λ k) (p2A_L k Λ) s ≠ 0 := by
        rwa [Ne, map_eq_zero_iff _ hinj]
      rw [has] at hs0
      have hz := left_ne_zero_of_mul hs0
      have ha0 := right_ne_zero_of_mul hs0
      rw [has, hbp] at hxs
      have hxe : x = b / a := by
        rw [eq_div_iff ha0]
        apply mul_left_cancel₀ hz
        rw [← hxs]
        ring
      rw [hxe]
      exact A.div_mem hb ha
    · set s' : MvPolynomial Λ k :=
        MvPolynomial.X v * MvPolynomial.pderiv v s - MvPolynomial.C (m v : k) * s with hs'
      set p' : MvPolynomial Λ k :=
        MvPolynomial.X v * MvPolynomial.pderiv v p - MvPolynomial.C (m v : k) * p with hp'
      have hcs : ∀ l, s'.coeff l = ((l v : k) - (m v : k)) * s.coeff l := by
        intro l
        rw [hs', AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, p2A_coeff_euler,
          MvPolynomial.coeff_C_mul, sub_mul]
      have hcp : ∀ l, p'.coeff l = ((l v : k) - (m v : k)) * p.coeff l := by
        intro l
        rw [hp', AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, p2A_coeff_euler,
          MvPolynomial.coeff_C_mul, sub_mul]
      have hrel : x * algebraMap (MvPolynomial Λ k) (p2A_L k Λ) s' =
          algebraMap (MvPolynomial Λ k) (p2A_L k Λ) p' := by
        have h1 := congrArg (p2A_deltaK k v) hxs
        rw [Derivation.leibniz, show p2A_deltaK k v x = 0 from hx, smul_zero, add_zero,
          smul_eq_mul, p2A_deltaK_algebraMap, p2A_deltaK_algebraMap] at h1
        rw [hs', hp', map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, mul_sub]
        rw [show algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.X v) =
          p2A_z k v from rfl, ← h1, ← hxs]
        ring
      have hsub : ∀ (f f' : MvPolynomial Λ k),
          (∀ l, f'.coeff l = ((l v : k) - (m v : k)) * f.coeff l) →
          f'.support ⊆ f.support.erase m := by
        intro f f' hf l hl
        rw [MvPolynomial.mem_support_iff, hf] at hl
        rw [Finset.mem_erase, MvPolynomial.mem_support_iff]
        refine ⟨?_, right_ne_zero_of_mul hl⟩
        rintro rfl
        simp at hl
      have hcard : s'.support.card + p'.support.card < n := by
        rw [← hn]
        have h1 := Finset.card_le_card (hsub s s' hcs)
        have h2 := Finset.card_le_card (hsub p p' hcp)
        have h4 := Finset.card_erase_le (s := p.support) (a := m)
        have h5 := Finset.card_erase_lt_of_mem hm
        omega
      have hs'0 : s' ≠ 0 := by
        intro h0
        have hp'0 : p' = 0 := by
          apply hinj
          rw [← hrel, h0, map_zero, mul_zero]
        apply hT
        intro l hl
        rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff] at hl
        have h1 : ((l v : k) - (m v : k)) = 0 := by
          rcases hl with hl | hl
          · have h2 := hcs l
            rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h2
            exact (mul_eq_zero.mp h2.symm).resolve_right hl
          · have h2 := hcp l
            rw [hp'0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h2
            exact (mul_eq_zero.mp h2.symm).resolve_right hl
        exact_mod_cast sub_eq_zero.mp h1
      exact ih _ hcard s' p' rfl hs'0 hrel
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial Λ k) x
  have hb0 : algebraMap (MvPolynomial Λ k) (p2A_L k Λ) b ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact nonZeroDivisors.ne_zero hb
  exact key _ b a rfl (nonZeroDivisors.ne_zero hb) (div_mul_cancel₀ _ hb0)

/-- (Section 3, l.64-65, S3.05) on functions of the u_w = z_w^q, i.e. on all of E_G^*, the chain
rule gives z_v ∂/∂z_v = q u_v ∂/∂u_v; the library has it for polynomials in the u_w only. -/
theorem p2Y_chain_rule {k : Type*} [Field k] {Λ : Type*} (q : ℕ) (v : Λ) :
    (∀ x ∈ p2A_Estar k Λ q, ∃ P R : MvPolynomial Λ k,
      x = MvPolynomial.aeval (fun w : Λ ↦ p2A_z k w ^ q) P /
        MvPolynomial.aeval (fun w : Λ ↦ p2A_z k w ^ q) R) ∧
    ∀ P R : MvPolynomial Λ k, MvPolynomial.aeval (fun w : Λ ↦ p2A_z k w ^ q) R ≠ 0 →
      p2A_delta k v (MvPolynomial.aeval (fun w : Λ ↦ p2A_z k w ^ q) P /
          MvPolynomial.aeval (fun w : Λ ↦ p2A_z k w ^ q) R) =
        (q : p2A_L k Λ) * p2A_z k v ^ q *
          (MvPolynomial.aeval (fun w : Λ ↦ p2A_z k w ^ q)
              (MvPolynomial.pderiv v P * R - P * MvPolynomial.pderiv v R) /
            MvPolynomial.aeval (fun w : Λ ↦ p2A_z k w ^ q) R ^ 2) := by
  refine ⟨fun x hx ↦ ?_, fun P R hR ↦ ?_⟩
  · exact (IntermediateField.mem_adjoin_range_iff k _ x).1 hx
  · have h : ∀ T : MvPolynomial Λ k,
        p2A_deltaK k v (MvPolynomial.aeval (fun w : Λ ↦ p2A_z k w ^ q) T) =
          (q : p2A_L k Λ) * p2A_z k v ^ q *
            MvPolynomial.aeval (fun w : Λ ↦ p2A_z k w ^ q) (MvPolynomial.pderiv v T) :=
      p2A_delta_aeval_u k q v
    show p2A_deltaK k v _ = _
    rw [Derivation.leibniz_div, h, h, map_sub, map_mul, map_mul]
    simp only [smul_eq_mul]
    field_simp

set_option synthInstance.maxHeartbeats 200000 in
/-- (Section 3, l.249-250, S3.24) L_G/E_G^* is the splitting field of the separable polynomials X^q
- u_v. -/
theorem p2Y_splitting_field {k : Type*} [Field k] {Λ : Type*} [Fintype Λ] {q : ℕ} [NeZero q] {ζ : k}
    (hζ : IsPrimitiveRoot ζ q) :
    (∀ v : Λ, (X ^ q - C (⟨p2A_z k v ^ q, p2A_u_mem_Estar k q v⟩ : p2A_Estar k Λ q)).Separable) ∧
      (∏ v : Λ, (X ^ q - C (⟨p2A_z k v ^ q, p2A_u_mem_Estar k q v⟩ :
        p2A_Estar k Λ q))).IsSplittingField (p2A_Estar k Λ q) (p2A_L k Λ) := by
  classical
  have hzne : ∀ v : Λ, p2A_z k v ≠ 0 := fun v ↦ by
    rw [p2A_z, Ne, map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial Λ k) (p2A_L k Λ))]
    exact MvPolynomial.X_ne_zero v
  refine ⟨fun v ↦ ?_, ?_⟩
  · refine separable_X_pow_sub_C _ ?_ ?_
    · have h : ((q : ℕ) : k) ≠ 0 := (hζ.neZero').out
      have h2 := (map_ne_zero (algebraMap k (p2A_Estar k Λ q))).2 h
      rwa [map_natCast] at h2
    · intro h
      exact pow_ne_zero q (hzne v) (congrArg Subtype.val h)
  · have hne : ∏ v : Λ, (X ^ q - C (⟨p2A_z k v ^ q, p2A_u_mem_Estar k q v⟩ :
        p2A_Estar k Λ q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ ↦ X_pow_sub_C_ne_zero (NeZero.pos q) _
    rw [isSplittingField_iff_intermediateField]
    constructor
    · rw [Polynomial.map_prod]
      refine Splits.prod fun v _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        (hζ.map_of_injective (algebraMap k (p2A_L k Λ)).injective) (α := p2A_z k v) rfl
    · rw [eq_top_iff, ← p2A_adjoin_z_Estar k Λ q]
      refine IntermediateField.adjoin.mono _ _ _ ?_
      rintro _ ⟨v, rfl⟩
      rw [mem_rootSet]
      refine ⟨hne, ?_⟩
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [map_sub, map_pow, aeval_X, aeval_C]
      exact sub_self _

/-- (Section 4, l.220-223, S4.24) multiplication by P^j identifies E[Z]/(P) with (P^j)/(P^(j+1)),
and on this quotient a acts as multiplication by its class a_i. -/
theorem p2Y_filtration_step {F : Type*} [Field F] (P : F[X]) (hP : P ≠ 0) (j : ℕ) :
    ∃ φ : (F[X] ⧸ Ideal.span {P}) ≃ₗ[F[X]]
        (↥(Ideal.span {P ^ j}) ⧸ (Ideal.span {P ^ (j + 1)}).submoduleOf (Ideal.span {P ^ j})),
      ∀ a g : F[X], φ (Submodule.Quotient.mk (a * g)) =
        Submodule.Quotient.mk ⟨a * (P ^ j * g), Ideal.mul_mem_left _ _
          (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))⟩ := by
  let f : F[X] →ₗ[F[X]] ↥(Ideal.span {P ^ j}) :=
    { toFun := fun g ↦ ⟨P ^ j * g, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun a b ↦ Subtype.ext (by simp [mul_left_comm]) }
  let g := (Submodule.mkQ ((Ideal.span {P ^ (j + 1)}).submoduleOf (Ideal.span {P ^ j}))) ∘ₗ f
  have hsurj : Function.Surjective g := by
    refine (Submodule.mkQ_surjective _).comp ?_
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
    exact ⟨c, rfl⟩
  have hker : LinearMap.ker g = Ideal.span {P} := by
    ext x
    rw [LinearMap.mem_ker]
    show Submodule.mkQ _ (f x) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show P ^ j * x ∈ Ideal.span {P ^ (j + 1)} ↔ _
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero j hP)]
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj),
    fun a b ↦ ?_⟩
  show Submodule.Quotient.mk (f (a * b)) = _
  congr 1
  exact Subtype.ext (mul_left_comm _ _ _)

/-- (Section 4, l.390-391, S4.39) differentiation (ξ ∂_ξ) and integration with zero constant term
preserve coefficientwise limits. -/
theorem p2Y_coefficientwise_limit {R : Type*} [Field R] [CharZero R] (S : ℕ → PowerSeries R)
    (T : PowerSeries R)
    (h : ∀ n, ∀ᶠ L in atTop, PowerSeries.coeff n (S L) = PowerSeries.coeff n T) :
    (∀ n, ∀ᶠ L in atTop, PowerSeries.coeff n (PowerSeries.X * d⁄dX (S L)) =
        PowerSeries.coeff n (PowerSeries.X * d⁄dX T)) ∧
      ∀ n, ∀ᶠ L in atTop,
        PowerSeries.coeff n (PowerSeries.mk fun i ↦ (i : R)⁻¹ * PowerSeries.coeff i (S L)) =
          PowerSeries.coeff n (PowerSeries.mk fun i ↦ (i : R)⁻¹ * PowerSeries.coeff i T) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · filter_upwards [h n] with L hL
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hL]
  · filter_upwards [h n] with L hL
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hL]

/-- (Section 3, l.51-52, S3.04) at a vertex of degree d the exponents r = k - d s range over all the
integers from -d to d (the library has d = 6). -/
theorem p2Y_exponent_range_general (d : ℕ) (r : ℤ) : (-(d : ℤ) ≤ r ∧ r ≤ d) ↔
    ∃ k s : ℤ, 0 ≤ k ∧ k ≤ d ∧ (s = 0 ∨ s = 1) ∧ r = k - d * s := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : 0 ≤ r
    · exact ⟨r, 0, h, h2, Or.inl rfl, by ring⟩
    · exact ⟨r + d, 1, by linarith, by linarith, Or.inr rfl, by ring⟩
  · rintro ⟨k, s, h1, h2, rfl | rfl, rfl⟩
    · constructor <;> linarith
    · constructor <;> linarith

/-- (Section 3, l.395-398, S3.38) a ℚ-basis of ℚ(ζ_d) remains linearly independent over ℚ(y,t). -/
theorem p2Y_basis_independent (d : ℕ) [NeZero d] {F' L : Type*} [Field F'] [Algebra ℚ F']
    [IsCyclotomicExtension {d} ℚ F'] [Field L] [Algebra (RatFunc (RatFunc ℚ)) L]
    [IsCyclotomicExtension {d} (RatFunc (RatFunc ℚ)) L] (f : F' →+* L) {ι : Type*}
    (b : Module.Basis ι ℚ F') : LinearIndependent (RatFunc (RatFunc ℚ)) (fun i ↦ f (b i)) := by
  classical
  have hfin : FiniteDimensional ℚ F' := IsCyclotomicExtension.finiteDimensional {d} ℚ F'
  have : Finite ι := Module.Finite.finite_basis b
  cases nonempty_fintype ι
  set K := RatFunc (RatFunc ℚ)
  set W := Submodule.span K (Set.range fun i ↦ f (b i)) with hW
  have hchar : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hmem : ∀ x : F', f x ∈ W := by
    intro x
    rw [← b.sum_repr x, map_sum]
    refine W.sum_mem fun i _ ↦ ?_
    have h1 : f (b.repr x i • b i) = (algebraMap ℚ K (b.repr x i)) • f (b i) := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      congr 1
      rw [eq_ratCast, eq_ratCast, map_ratCast, map_ratCast]
    rw [h1]
    exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hζ := IsCyclotomicExtension.zeta_spec d ℚ F'
  have hζL : IsPrimitiveRoot (f (IsCyclotomicExtension.zeta d ℚ F')) d :=
    hζ.map_of_injective f.injective
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · intro x _
    have hx : x ∈ Algebra.adjoin K {f (IsCyclotomicExtension.zeta d ℚ F')} := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζL]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, hp⟩ := hx
    rw [← hp]
    show aeval (R := K) _ p ∈ W
    rw [aeval_eq_sum_range]
    refine W.sum_mem fun i _ ↦ W.smul_mem _ ?_
    rw [← map_pow]
    exact hmem _
  · rw [← Module.finrank_eq_card_basis b, p2B_cyclotomic_finrank d L,
      IsCyclotomicExtension.finrank (n := d) F' (cyclotomic.irreducible_rat (NeZero.pos d))]

/-- (Section 3, l.451-453, S3.43) every automorphism of ℚ(ζ_m)/ℚ permutes the factors Q(ζ_m^j t, y)
of the product in (eq:allroots) and fixes the product. -/
theorem p2Y_automorphism_factors (Q : (ℤ[X])[X]) (m : ℕ) (hm : 0 < m) {F : Type*} [Field F]
    (σ : F ≃+* F)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    Set.BijOn σ {η : F | η ^ m = 1} {η : F | η ^ m = 1} ∧
      (∀ η : F, ((Q.map (mapRingHom (Int.castRingHom F))).comp (C (C η) * X)).map
          (mapRingHom (σ : F →+* F)) =
        (Q.map (mapRingHom (Int.castRingHom F))).comp (C (C (σ η)) * X)) ∧
      (p2B_rotProd (Q.map (mapRingHom (Int.castRingHom F))) (C ζ) m).map
          (mapRingHom (σ : F →+* F)) =
        p2B_rotProd (Q.map (mapRingHom (Int.castRingHom F))) (C ζ) m := by
  have hQ : (Q.map (mapRingHom (Int.castRingHom F))).map (mapRingHom (σ : F →+* F)) =
      Q.map (mapRingHom (Int.castRingHom F)) := by
    rw [Polynomial.map_map]
    congr 1
    ext <;> simp
  refine ⟨⟨fun η hη ↦ ?_, σ.injective.injOn, fun η hη ↦ ⟨σ.symm η, ?_, by simp⟩⟩,
    fun η ↦ ?_, ?_⟩
  · show σ η ^ m = 1
    rw [← map_pow, show η ^ m = 1 from hη, map_one]
  · show σ.symm η ^ m = 1
    rw [← map_pow, show η ^ m = 1 from hη, map_one]
  · rw [Polynomial.map_comp, hQ]
    simp
  · have h1 : IsPrimitiveRoot (C ζ : F[X]) m := hζ.map_of_injective C_injective
    have h2 : IsPrimitiveRoot (C (σ ζ) : F[X]) m :=
      (hζ.map_of_injective σ.injective).map_of_injective C_injective
    rw [p2B_rotProd_map, hQ, ← p2B_normPoly_eq_rotProd _ m hm h1]
    have h3 : (mapRingHom (σ : F →+* F)) (C ζ) = C (σ ζ) := by simp
    rw [h3, ← p2B_normPoly_eq_rotProd _ m hm h2]

/-- (Section 5, l.173-176, the line with p2H_cos_pow) λ^n = e^{-inθ} (1 + e^{iθ})^{2n}/4^n, λ =
cos²(θ/2). -/
theorem p2Y_lambda_pow (n : ℕ) (θ : ℝ) :
    (((Real.cos (θ / 2) ^ 2) ^ n : ℝ) : ℂ) =
      Complex.exp (-(n * θ * Complex.I)) / 4 ^ n *
        (1 + Complex.exp (θ * Complex.I)) ^ (2 * n) := by
  have h1 : (1 + Complex.exp (θ * Complex.I)) ^ 2 =
      4 * Complex.exp (θ * Complex.I) * (Complex.cos (θ / 2)) ^ 2 := by
    have h2 : Complex.exp (θ * Complex.I) =
        Complex.exp (θ / 2 * Complex.I) * Complex.exp (θ / 2 * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h3 : Complex.exp (θ / 2 * Complex.I) * Complex.exp (-(θ / 2) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
    rw [Complex.cos, h2]
    linear_combination (-2 * Complex.exp (θ / 2 * Complex.I) ^ 2 -
      (Complex.exp (θ / 2 * Complex.I) * Complex.exp (-(θ / 2) * Complex.I) + 1)) * h3
  have h4 : Complex.exp (-(n * θ * Complex.I)) * Complex.exp (θ * Complex.I) ^ n = 1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  rw [pow_mul, h1, mul_pow, mul_pow]
  push_cast
  revert h4
  generalize Complex.exp (-(n * θ * Complex.I)) = a
  generalize Complex.exp (θ * Complex.I) ^ n = b
  generalize (Complex.cos (θ / 2) ^ 2) ^ n = c
  intro h4
  field_simp
  linear_combination (-c) * h4

/-- (Section 4, l.230-233, S4.24) the embeddings of L_i = E[Z]/(P_i) into an algebraically closed
field send the class of Z to the distinct roots of P_i, each root exactly once. -/
theorem p2Y_embeddings_roots {F : Type*} [Field F] [CharZero F] (P : F[X]) (hP : Irreducible P)
    (K : Type*)
    [Field K] [Algebra F K] [IsAlgClosed K] :
    (P.aroots K).Nodup ∧ Multiset.card (P.aroots K) = P.natDegree ∧
      Set.BijOn (fun φ : AdjoinRoot P →ₐ[F] K ↦ φ (AdjoinRoot.root P)) Set.univ
        {r : K | r ∈ P.aroots K} := by
  refine ⟨nodup_roots hP.separable.map, ?_, fun φ _ ↦ ?_, fun φ _ ψ _ h ↦ ?_, fun r hr ↦ ?_⟩
  · rw [Polynomial.aroots, ← (IsAlgClosed.splits (P.map (algebraMap F K))).natDegree_eq_card_roots,
      natDegree_map]
  · refine mem_aroots.2 ⟨hP.ne_zero, ?_⟩
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  · exact AdjoinRoot.algHom_ext h
  · have h := (mem_aroots.1 hr).2
    exact ⟨AdjoinRoot.liftAlgHom P (Algebra.ofId F K) r h, trivial,
      AdjoinRoot.liftAlgHom_root _ _ _ _⟩

/-- (Section 6, l.201-202, S6.25) at 0 < y < 1 every exact representation F of the normalized
pressure has [t]F = y^3, hence B_1(y) = (1 - y^3)/(1 - y) = 1 + y + y^2. -/
theorem p2Y_first_coefficient {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {F : ℂ → ℂ} (hF : p2D_IsRep y F) :
    PowerSeries.coeff 1 (p2D_taylor F) = ((y ^ 3 : ℝ) : ℂ) ∧
      aeval y (exAE_B 1) = (1 - y ^ 3) / (1 - y) ∧ aeval y (exAE_B 1) = 1 + y + y ^ 2 := by
  obtain ⟨h1, -, -, h4⟩ := p2C_example_one
  have hB : aeval y (exAE_B 1) = 1 + y + y ^ 2 := by
    rw [h4]
    simp
  refine ⟨?_, ?_, hB⟩
  · rw [p2D_rep_taylor hy0 hy1.le hF, PowerSeries.coeff_map, p2D_fser, PowerSeries.coeff_mk, h1]
    simp
  · rw [hB, eq_div_iff (by linarith)]
    ring

/-- (Section 5, l.247-250, used in S5.24) ψ_V(y,h) = log(2 cosh h) + 3K + V^{-1} log R_V, with R_V
as the function of ξ = ξ_0 sech² h that is differentiated in (eq:invariant-magnetization). -/
theorem p2Y_pressure_ratio (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (h : ℝ) :
    p2E_psi L K h = Real.log (2 * Real.cosh h) + 3 * K +
      Real.log (p2E_RV L K (exAE_d K / Real.cosh h ^ 2)) / (L : ℝ) ^ 3 := by
  have hy : 1 - exAE_y K ≠ 0 := by
    have h1 : exAE_y K < 1 := by
      rw [exAE_y, Real.exp_lt_one_iff]
      linarith
    linarith
  have h1 := (p2E_pressure_correction L K hK h).1
  have h2 : p2E_RV L K (exAE_d K / Real.cosh h ^ 2) =
      (exAH_QR L K).eval (Real.exp (-2 * h)) / (1 + Real.exp (-2 * h)) ^ (L ^ 3) := by
    rw [← (p2Y_log_analytic L K).2.2.1 h, p2E_RV, exAE_d]
    congr 1
    field_simp
  rw [h2]
  linarith

end Ising3D
