import Ising.Shared.Anisotropic.Domain.SlopeDefinitions

/-!
# The Riesz projection is the spectral projection

Combined manuscript, proof of Lemma `aniso:rationality`: "Denoting by `Π` the Riesz projection
associated with the first disc and setting `a = ⟨∅|Π|∅⟩` ...".

Let `P` be an idempotent with `T P = P T = λ P`, and `Q = T - λ P` (so `Q P = P Q = 0`). For
`ξ ≠ λ` with `|ξ| > ‖Q‖` the resolvent splits as
`(ξ - T)⁻¹ = (ξ - λ)⁻¹ P + (ξ - Q)⁻¹ (1 - P)`.

`combRZ_riesz_eq_of_split`: if `|λ - 1| < 1/4` and `‖Q‖ ≤ 1/2`, the second term is holomorphic
on a neighbourhood of the closed disc `|ξ - 1| ≤ 1/4` (there `|ξ| ≥ 3/4`), so the contour
integral `combRZ_riesz T` equals `P` (`circleIntegral.integral_sub_inv_of_mem_ball` for the first
term and the Cauchy-Goursat theorem for a disc for the second).
-/

set_option autoImplicit false

open scoped Matrix.Norms.Operator

namespace Ising3D

/-- **The Riesz projection is the spectral projection.** Let `P² = P`, `T P = P T = λ P`,
`|λ - 1| < 1/4` and `‖T - λ P‖ ≤ 1/2` (`ℓ∞` operator norm). Then the contour integral
`(2πi)⁻¹ ∮_{|ξ - 1| = 1/4} (ξ - T)⁻¹ dξ` equals `P`. -/
theorem combRZ_riesz_eq_of_split {ι : Type*} [Fintype ι] [DecidableEq ι] (T P : Matrix ι ι ℂ)
    (lam : ℂ) (hlam : ‖lam - 1‖ < 1 / 4) (hPP : P * P = P) (hTP : T * P = lam • P)
    (hPT : P * T = lam • P) (hQ : combRZ_opNorm (T - lam • P) ≤ 1 / 2) :
    combRZ_riesz T = P := by
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix ι ι ℂ, Q = T - lam • P := ⟨_, rfl⟩
  have hQn : ‖Q‖ ≤ 1 / 2 := hQdef ▸ hQ
  have hPQ : P * Q = 0 := by
    rw [hQdef, mul_sub, hPT, mul_smul_comm, hPP, sub_self]
  have hunit : ∀ ξ : ℂ, 1 / 2 < ‖ξ‖ → IsUnit (ξ • (1 : Matrix ι ι ℂ) - Q) := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hξ
      linarith
    have hsmall : ‖ξ⁻¹ • Q‖ < 1 := by
      rw [norm_smul, norm_inv]
      calc ‖ξ‖⁻¹ * ‖Q‖ ≤ ‖ξ‖⁻¹ * (1 / 2) :=
            mul_le_mul_of_nonneg_left hQn (inv_nonneg.2 (norm_nonneg _))
        _ < 1 := by
          rw [inv_mul_lt_iff₀ (by linarith)]
          linarith
    have h := (isUnit_one_sub_of_norm_lt_one hsmall).smul (Units.mk0 ξ hξ0)
    rwa [Units.smul_def, Units.val_mk0, smul_sub, smul_smul, mul_inv_cancel₀ hξ0,
      one_smul] at h
  have hsplit : ∀ ξ : ℂ, 1 / 2 < ‖ξ‖ → ξ ≠ lam →
      combRZ_res T ξ = (ξ - lam)⁻¹ • P + (ξ • (1 : Matrix ι ι ℂ) - Q)⁻¹ * (1 - P) := by
    intro ξ hξ hξl
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hξ
      linarith
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hunit ξ hξ)
    set R := (ξ • (1 : Matrix ι ι ℂ) - Q)⁻¹ with hR
    have hRr : (ξ • (1 : Matrix ι ι ℂ) - Q) * R = 1 := Matrix.mul_nonsing_inv _ hdet
    have hPR : P * R = ξ⁻¹ • P := by
      have h1 : P * (ξ • (1 : Matrix ι ι ℂ) - Q) = ξ • P := by
        rw [mul_sub, hPQ, sub_zero, mul_smul_comm, mul_one]
      have h2 : P * (ξ • (1 : Matrix ι ι ℂ) - Q) * R = ξ • (P * R) := by
        rw [h1, smul_mul_assoc]
      rw [mul_assoc, hRr, mul_one] at h2
      conv_rhs => rw [h2]
      rw [smul_smul, inv_mul_cancel₀ hξ0, one_smul]
    have hA : (ξ • (1 : Matrix ι ι ℂ) - T) * P = (ξ - lam) • P := by
      rw [sub_mul, smul_mul_assoc, one_mul, hTP, sub_smul]
    have hB : (ξ • (1 : Matrix ι ι ℂ) - T) * R = 1 - (lam * ξ⁻¹) • P := by
      have hsub : ξ • (1 : Matrix ι ι ℂ) - T = (ξ • (1 : Matrix ι ι ℂ) - Q) - lam • P := by
        rw [hQdef]
        abel
      rw [hsub, sub_mul, hRr, smul_mul_assoc, hPR, smul_smul]
    have hP1 : P * (1 - P) = 0 := by
      rw [mul_sub, mul_one, hPP, sub_self]
    have hξl0 : ξ - lam ≠ 0 := sub_ne_zero.2 hξl
    unfold combRZ_res
    apply Matrix.inv_eq_right_inv
    rw [mul_add, mul_smul_comm, hA, smul_smul, inv_mul_cancel₀ hξl0, one_smul, ← mul_assoc, hB,
      sub_mul, one_mul, smul_mul_assoc, hP1, smul_zero, sub_zero, add_sub_cancel]
  have hdiff : ∀ i j : ι, ∀ ξ : ℂ, 1 / 2 < ‖ξ‖ →
      DifferentiableAt ℂ (fun ζ : ℂ ↦ ((ζ • (1 : Matrix ι ι ℂ) - Q)⁻¹ * (1 - P)) i j) ξ := by
    intro i j ξ hξ
    let L : Matrix ι ι ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
    have h1 : DifferentiableAt ℂ (fun ζ : ℂ ↦ ζ • (1 : Matrix ι ι ℂ) - Q) ξ :=
      (differentiableAt_id.smul_const _).sub_const _
    have h2 : DifferentiableAt ℂ (Ring.inverse ∘ fun ζ : ℂ ↦ ζ • (1 : Matrix ι ι ℂ) - Q) ξ :=
      (differentiableAt_inverse (hunit ξ hξ)).comp ξ h1
    have h3 : DifferentiableAt ℂ
        (fun ζ : ℂ ↦ Ring.inverse (ζ • (1 : Matrix ι ι ℂ) - Q) * (1 - P)) ξ :=
      h2.mul_const (1 - P)
    have hfun : (fun ζ : ℂ ↦ ((ζ • (1 : Matrix ι ι ℂ) - Q)⁻¹ * (1 - P)) i j) =
        L ∘ fun ζ : ℂ ↦ Ring.inverse (ζ • (1 : Matrix ι ι ℂ) - Q) * (1 - P) := by
      funext ζ
      simp [L, Matrix.nonsing_inv_eq_ringInverse]
    rw [hfun]
    exact L.differentiableAt.comp ξ h3
  have hne : ∀ ξ ∈ Metric.sphere (1 : ℂ) (1 / 4), 1 / 2 < ‖ξ‖ ∧ ξ ≠ lam := by
    intro ξ hξ
    rw [mem_sphere_iff_norm] at hξ
    refine ⟨?_, ?_⟩
    · have h := norm_sub_norm_le (1 : ℂ) ξ
      rw [norm_sub_rev, hξ, norm_one] at h
      linarith
    · rintro rfl
      linarith
  have hball : ∀ ξ ∈ Metric.closedBall (1 : ℂ) (1 / 4), 1 / 2 < ‖ξ‖ := by
    intro ξ hξ
    rw [mem_closedBall_iff_norm] at hξ
    have h := norm_sub_norm_le (1 : ℂ) ξ
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hlamb : lam ∈ Metric.ball (1 : ℂ) (1 / 4) := by
    rw [mem_ball_iff_norm]
    exact hlam
  ext i j
  set g : ℂ → ℂ := fun ζ ↦ ((ζ • (1 : Matrix ι ι ℂ) - Q)⁻¹ * (1 - P)) i j with hg
  have hgd : DifferentiableOn ℂ g (Metric.closedBall 1 (1 / 4)) := fun ξ hξ ↦
    (hdiff i j ξ (hball ξ hξ)).differentiableWithinAt
  have heq : Set.EqOn (fun ξ ↦ combRZ_res T ξ i j) (fun ξ ↦ P i j * (ξ - lam)⁻¹ + g ξ)
      (Metric.sphere 1 (1 / 4)) := by
    intro ξ hξ
    obtain ⟨h1, h2⟩ := hne ξ hξ
    simp only [hsplit ξ h1 h2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hg]
    ring
  have hi1 : CircleIntegrable (fun ξ ↦ P i j * (ξ - lam)⁻¹) 1 (1 / 4) := by
    have hc : ContinuousOn (fun ξ : ℂ ↦ (ξ - lam)⁻¹) (Metric.sphere 1 (1 / 4)) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun ξ hξ ↦ sub_ne_zero.2 (hne ξ hξ).2
    exact (continuousOn_const.mul hc).circleIntegrable (by norm_num)
  have hi2 : CircleIntegrable g 1 (1 / 4) :=
    (hgd.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable (by norm_num)
  rw [combRZ_riesz_apply, circleIntegral.integral_congr (by norm_num) heq,
    circleIntegral.integral_add hi1 hi2, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball hlamb,
    (hgd.diffContOnCl_ball subset_rfl).circleIntegral_eq_zero (by norm_num), add_zero,
    mul_comm (P i j), ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

end Ising3D
