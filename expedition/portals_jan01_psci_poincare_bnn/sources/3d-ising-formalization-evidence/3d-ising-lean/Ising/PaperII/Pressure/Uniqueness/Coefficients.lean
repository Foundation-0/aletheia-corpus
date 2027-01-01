import Ising.Shared.HighField.Scalar.Main

/-!
# Paper II, stage P2D: a bound from finitely many coefficients, and the fixed point

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), section 6.4
(`sections/06-magnetic-field.tex`): the sentence "the fixed point `U_*(t)` exists and is unique by
contraction" (l.233), the admissible class (eq:scalar-positivity) (l.245-251), and the paragraph
"A bound from finitely many coefficients" (l.323-338, (eq:coefficient-stability)).

The paper's admissible functions are the library's class `HfScalarClass` (`p2D_class_iff`), the
physical `f_y` is `hfScalar K`, `y = e^{-4K}`, and `[t^m] F` is `F^{(m)}(0)/m!`.

* `p2D_fixed_point_exists_unique`, `p2D_fixed_point_family`: existence and uniqueness of the
  fixed point of a contraction of a closed ball;
* `p2D_class_iff`: `HfScalarClass` is the class (eq:scalar-positivity);
* `p2D_coeff_le_of_re_nonneg`, `p2D_class_coeff_le`: `|[t^m] F| ≤ 1/m` for every admissible `F`
  (l.331-333), by the Fourier coefficients of `Re M_F` on circles;
* `p2D_hfScalar_taylor`: `[t^m] f_y = b_m(K)`, the Mayer coefficient of the library;
* `p2D_tail_bound`: the tail estimate behind (eq:coefficient-stability);
* `p2D_coefficient_stability_class`, `p2D_coefficient_stability`: (eq:coefficient-stability);
* `p2D_interior_bound_of_anchor`, `p2D_zero_field_bound_of_anchor`: the two stability estimates
  (eq:scalar-stability), (eq:scalar-endpoint) with `δ` replaced by ANY bound for `|F - f_y|` on
  the circle `|t| = r₀`, without the contraction hypotheses;
* `p2D_coefficient_interior_bound`, `p2D_coefficient_zero_field_bound`: the closing sentence of
  the paragraph (l.335-338): the right side of (eq:coefficient-stability) in place of `δ`.
-/

open Filter Topology Metric

set_option autoImplicit false

namespace Ising3D

/-! ### The fixed point -/

/-- **Existence and uniqueness of the fixed point of a contraction of a closed ball.** In a
complete normed group, a map sending the closed ball of radius `ρ ≥ 0` about `0` into itself
and Lipschitz with a constant `q < 1` on that ball has exactly one fixed point in the ball. -/
theorem p2D_fixed_point_exists_unique {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {T : X → X} {ρ q : ℝ} (hρ : 0 ≤ ρ) (hq : q < 1) (hmaps : ∀ u : X, ‖u‖ ≤ ρ → ‖T u‖ ≤ ρ)
    (hlip : ∀ u v : X, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖T u - T v‖ ≤ q * ‖u - v‖) :
    ∃! u : X, ‖u‖ ≤ ρ ∧ u = T u := by
  have hSc : IsClosed (closedBall (0 : X) ρ) := isClosed_closedBall
  have : CompleteSpace (closedBall (0 : X) ρ) := hSc.completeSpace_coe
  have : Nonempty (closedBall (0 : X) ρ) := ⟨⟨0, mem_closedBall_self hρ⟩⟩
  let f : closedBall (0 : X) ρ → closedBall (0 : X) ρ := fun u ↦
    ⟨T u, mem_closedBall_zero_iff.2 (hmaps _ (mem_closedBall_zero_iff.1 u.2))⟩
  let k : NNReal := ⟨max q 0, le_max_right _ _⟩
  have hk : ContractingWith k f := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    · rw [← NNReal.coe_lt_coe]
      exact max_lt hq zero_lt_one
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      calc ‖T u - T v‖ ≤ q * ‖(u : X) - v‖ :=
            hlip _ _ (mem_closedBall_zero_iff.1 u.2) (mem_closedBall_zero_iff.1 v.2)
        _ ≤ max q 0 * ‖(u : X) - v‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine ⟨(ContractingWith.fixedPoint f hk : closedBall (0 : X) ρ),
    ⟨mem_closedBall_zero_iff.1 (ContractingWith.fixedPoint f hk).2,
      (congrArg Subtype.val hk.fixedPoint_isFixedPt).symm⟩, ?_⟩
  rintro v ⟨hv, hTv⟩
  have hfix : Function.IsFixedPt f ⟨v, mem_closedBall_zero_iff.2 hv⟩ := Subtype.ext hTv.symm
  exact congrArg Subtype.val (hk.fixedPoint_unique hfix)

/-- **"The fixed point `U_*(t)` exists and is unique by contraction"** (section 6.4, l.233).
Under (eq:boundary-contraction) for the maps `R_t` (`|t| ≤ 1/32`, closed ball `D_X` of radius
`1/4` of a complex Banach space, Lipschitz constant `1/2`), there is a family `U_*(t)` of fixed
points in `D_X`, and every fixed point of `R_t` in `D_X` is `U_*(t)`. -/
theorem p2D_fixed_point_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (R : ℂ → X → X)
    (hR_maps : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u : X, ‖u‖ ≤ 1 / 4 → ‖R z u‖ ≤ 1 / 4)
    (hR_lip : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
      ‖R z u - R z v‖ ≤ 1 / 2 * ‖u - v‖) :
    ∃ uStar : ℂ → X,
      (∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ‖uStar z‖ ≤ 1 / 4 ∧ uStar z = R z (uStar z)) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u : X, ‖u‖ ≤ 1 / 4 → u = R z u → u = uStar z := by
  have hex : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∃! u : X, ‖u‖ ≤ 1 / 4 ∧ u = R z u := fun z hz ↦
    p2D_fixed_point_exists_unique (by norm_num) (by norm_num) (hR_maps z hz) (hR_lip z hz)
  classical
  refine ⟨fun z ↦ if hz : ‖z‖ ≤ 1 / 32 then (hex z hz).choose else 0, fun z hz ↦ ?_,
    fun z hz u hu hfix ↦ ?_⟩
  · simp only [hz, ↓reduceDIte]
    exact (hex z hz).choose_spec.1
  · simp only [hz, ↓reduceDIte]
    exact (hex z hz).choose_spec.2 u ⟨hu, hfix⟩

/-! ### The admissible class -/

/-- **The library class `HfScalarClass` is the admissible class (eq:scalar-positivity)**
(section 6.4, l.245-251): `F` holomorphic on the disk, `F(0) = 0`, `Re M_F ≥ 0` on the disk,
and `M_F(s)` a real number in `[0, 1]` for `0 < s < 1`, with `M_F(t) = 1 - 2 t F'(t)`. -/
theorem p2D_class_iff (F : ℂ → ℂ) :
    HfScalarClass F ↔
      DifferentiableOn ℂ F (ball 0 1) ∧ F 0 = 0 ∧
        (∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re) ∧
        ∀ s : ℝ, 0 < s → s < 1 →
          ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ hfScalarMag F (s : ℂ) = (x : ℂ) := by
  constructor
  · intro hF
    refine ⟨hF.differentiableOn, hF.map_zero, hF.mag_re_nonneg, fun s hs0 hs1 ↦ ?_⟩
    have hs : ‖(s : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      exact hs1
    refine ⟨(hfScalarMag F (s : ℂ)).re, hF.mag_re_nonneg _ hs, hF.mag_re_le_one s hs0 hs1, ?_⟩
    refine Complex.ext ?_ ?_
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      exact hF.mag_im_eq_zero s hs0 hs1
  · rintro ⟨hd, h0, hre, hreal⟩
    refine ⟨hd, h0, hre, fun x hx0 hx1 ↦ ?_, fun x hx0 hx1 ↦ ?_⟩
    · obtain ⟨t, -, -, ht⟩ := hreal x hx0 hx1
      rw [ht, Complex.ofReal_im]
    · obtain ⟨t, -, ht1, ht⟩ := hreal x hx0 hx1
      rw [ht, Complex.ofReal_re]
      exact ht1

/-! ### The coefficient bound -/

/-- A circle integral as an integral over the angle:
`∮_{|z|=r} φ(z) dz/z = i ∫_0^{2π} φ(r e^{iθ}) dθ`. -/
theorem p2D_circleIntegral_inv_mul (φ : ℂ → ℂ) {r : ℝ} (hr : r ≠ 0) :
    circleIntegral (fun z ↦ z⁻¹ * φ z) 0 r =
      Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, φ (circleMap 0 r θ) := by
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr
  simp only [deriv_circleMap, smul_eq_mul]
  field_simp

/-- **The Fourier-coefficient estimate on the circle `|t| = r`.** If `F` is holomorphic on the
open unit disk and `Re M_F ≥ 0` there, then `|F^{(k+1)}(0)|/k! ≤ r^{-(k+1)}` for `0 < r < 1`.
With `z = r e^{iθ}`: `∫ M_F dθ = 2π`, `∫ M_F z^{k+1} dθ = 0` and
`∫ M_F z^{-(k+1)} dθ = -4π F^{(k+1)}(0)/k!` by Cauchy's formulas; adding the conjugate of the
second to the third, `∫ 2 Re M_F · z^{-(k+1)} dθ = -4π F^{(k+1)}(0)/k!`, and the modulus of the
left side is at most `r^{-(k+1)} ∫ 2 Re M_F dθ = 4π r^{-(k+1)}`. -/
theorem p2D_coeff_le_aux {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re) (k : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    ‖iteratedDeriv (k + 1) F 0‖ / (k.factorial : ℝ) ≤ (r⁻¹) ^ (k + 1) := by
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
      (starRingEnd ℂ) (hfScalarMag F (circleMap 0 r θ)) * ((circleMap 0 r θ)⁻¹) ^ (k + 1) = 0 := by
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
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hbound : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
      ((2 * (hfScalarMag F (circleMap 0 r θ)).re : ℝ) : ℂ) * ((circleMap 0 r θ)⁻¹) ^ (k + 1)‖ ≤
        (r⁻¹) ^ (k + 1) * (4 * Real.pi) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hpi).trans ?_
    have hfun : (fun θ : ℝ ↦ ‖((2 * (hfScalarMag F (circleMap 0 r θ)).re : ℝ) : ℂ) *
        ((circleMap 0 r θ)⁻¹) ^ (k + 1)‖) =
        fun θ : ℝ ↦ (2 * (r⁻¹) ^ (k + 1)) * (hfScalarMag F (circleMap 0 r θ)).re := by
      funext θ
      have hnn : 0 ≤ (hfScalarMag F (circleMap 0 r θ)).re :=
        hre _ (mem_ball_zero_iff.1 (hz_mem θ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_pow, norm_inv, hz_norm θ]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    have hre_int : ∫ θ in (0 : ℝ)..2 * Real.pi, (hfScalarMag F (circleMap 0 r θ)).re =
        2 * Real.pi := by
      have h := intervalIntegral.intervalIntegral_re (𝕜 := ℂ)
        (hgc.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      have h' : ∫ θ in (0 : ℝ)..2 * Real.pi, (hfScalarMag F (circleMap 0 r θ)).re =
          (∫ θ in (0 : ℝ)..2 * Real.pi, hfScalarMag F (circleMap 0 r θ)).re := h
      rw [h', hA1]
      norm_cast
    rw [hre_int]
    apply le_of_eq
    ring
  rw [hsum] at hbound
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [norm_mul, norm_neg, norm_div, Complex.norm_natCast] at hbound
  have h4 : ‖(4 * Real.pi : ℂ)‖ = 4 * Real.pi := by
    rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h4] at hbound
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  have := le_of_mul_le_mul_left (by linarith : 4 * Real.pi * (‖iteratedDeriv (k + 1) F 0‖ /
    (k.factorial : ℝ)) ≤ 4 * Real.pi * (r⁻¹) ^ (k + 1)) hpos
  exact this

/-- **`|[t^m] F| ≤ 1/m`** (section 6.4, l.331-333), under the hypotheses actually used: `F`
holomorphic on the open unit disk with `Re M_F ≥ 0` there, `m ≥ 1`. (The `m`-th Fourier
coefficient of `Re M_F` on `|t| = r` is `-m r^m [t^m] F`; its modulus is at most the mean,
which is one; let `r ↑ 1`.) -/
theorem p2D_coeff_le_of_re_nonneg {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re) (m : ℕ) (hm : 1 ≤ m) :
    ‖iteratedDeriv m F 0 / (m.factorial : ℂ)‖ ≤ 1 / (m : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hlim : Tendsto (fun r : ℝ ↦ (r⁻¹) ^ (k + 1)) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (r⁻¹) ^ (k + 1)) 1 :=
      (continuousAt_inv₀ one_ne_zero).pow _
    have h := hc.tendsto
    simp only [inv_one, one_pow] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hle : ‖iteratedDeriv (k + 1) F 0‖ / (k.factorial : ℝ) ≤ 1 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact p2D_coeff_le_aux hF hre k hr.1 hr.2
  have hle' : ‖iteratedDeriv (k + 1) F 0‖ ≤ (k.factorial : ℝ) := (div_le_one hkf).mp hle
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [norm_div, Complex.norm_natCast, Nat.factorial_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) hk1]
  nlinarith

/-- **For every admissible `F`, `|[t^m] F| ≤ 1/m`** for `m ≥ 1` (section 6.4, l.331-333). -/
theorem p2D_class_coeff_le {F : ℂ → ℂ} (hF : HfScalarClass F) (m : ℕ) (hm : 1 ≤ m) :
    ‖iteratedDeriv m F 0 / (m.factorial : ℂ)‖ ≤ 1 / (m : ℝ) :=
  p2D_coeff_le_of_re_nonneg hF.differentiableOn hF.mag_re_nonneg m hm

/-- **The coefficients of an expansion on the unit disk are the Taylor coefficients**: if
`f(z) = Σ_n c_n z^n` for `|z| < 1`, with bounded coefficients `c_n`, then
`f^{(m)}(0)/m! = c_m`. -/
theorem p2D_taylor_coeff_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ} {B : ℝ} (hc : ∀ n : ℕ, ‖c n‖ ≤ B)
    (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) (m : ℕ) :
    iteratedDeriv m f 0 / (m.factorial : ℂ) = c m := by
  have hrad : ((1 : NNReal) : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ B fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
    exact hc n
  have hps : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0
      ((1 : NNReal) : ENNReal) := by
    refine ⟨hrad, by norm_num, fun {y} hy ↦ ?_⟩
    rw [Metric.eball_coe, mem_ball_zero_iff, NNReal.coe_one] at hy
    rw [zero_add]
    have h := hf y hy
    have hfun : (fun n : ℕ ↦ (FormalMultilinearSeries.ofScalars ℂ c n) fun _ : Fin n ↦ y) =
        fun n : ℕ ↦ c n * y ^ n := by
      funext n
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [hfun]
    exact h
  have h1 := hps.analyticAt.hasFPowerSeriesAt
  have h2 := hps.hasFPowerSeriesAt
  have heq := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (h1.eq_formalMultilinearSeries h2)
  exact congrFun heq m

/-- The Taylor coefficients of the physical scalar: for `K ≥ 0`,
`[t^m] f_y = F*_K^{(m)}(0)/m! = b_m(K)`, the Mayer coefficient of the library. -/
theorem p2D_hfScalar_taylor {K : ℝ} (hK : 0 ≤ K) (m : ℕ) :
    iteratedDeriv m (hfScalar K) 0 / (m.factorial : ℂ) = (mayerCoeff m K : ℂ) := by
  refine p2D_taylor_coeff_of_hasSum (c := fun n ↦ (mayerCoeff n K : ℂ)) (B := 1)
    (fun n ↦ ?_) (fun z hz ↦ ?_) m
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact hfScalar_abs_mayerCoeff_le_one hK n
  · exact (hfScalar_summable hK hz).hasSum

/-- **The tail estimate.** If two power series have coefficients bounded by `1/m` (`m ≥ 1`) and
agree in the terms of order `0, …, N`, then for `|z| ≤ r < 1` their sums differ by at most
`2 r^{N+1}/((N+1)(1-r))`. -/
theorem p2D_tail_bound (a b : ℕ → ℂ) (N : ℕ) (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ 1 / (m : ℝ))
    (hb : ∀ m : ℕ, 1 ≤ m → ‖b m‖ ≤ 1 / (m : ℝ)) (hab : ∀ m : ℕ, m ≤ N → a m = b m) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) {A B : ℂ}
    (hA : HasSum (fun m : ℕ ↦ a m * z ^ m) A) (hB : HasSum (fun m : ℕ ↦ b m * z ^ m) B) :
    ‖A - B‖ ≤ 2 * r ^ (N + 1) / ((N + 1) * (1 - r)) := by
  have hr1' : 0 < 1 - r := by linarith
  have hD : HasSum (fun m : ℕ ↦ (a m - b m) * z ^ m) (A - B) := by
    have h := hA.sub hB
    have hfun : (fun m : ℕ ↦ (a m - b m) * z ^ m) = fun m : ℕ ↦ a m * z ^ m - b m * z ^ m := by
      funext m
      ring
    rw [hfun]
    exact h
  have hzero : ∑ i ∈ Finset.range (N + 1), (a i - b i) * z ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hab i (by simpa [Nat.lt_succ_iff] using hi), sub_self, zero_mul]
  have hshift : HasSum (fun k : ℕ ↦ (a (k + (N + 1)) - b (k + (N + 1))) * z ^ (k + (N + 1)))
      (A - B) := by
    have h := (hasSum_nat_add_iff' (N + 1)).mpr hD
    rwa [hzero, sub_zero] at h
  have hgeo : HasSum (fun k : ℕ ↦ 2 / ((N : ℝ) + 1) * r ^ (N + 1) * r ^ k)
      (2 / ((N : ℝ) + 1) * r ^ (N + 1) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hbound := hshift.norm_le_of_bounded hgeo fun k ↦ ?_
  · calc ‖A - B‖ ≤ 2 / ((N : ℝ) + 1) * r ^ (N + 1) * (1 - r)⁻¹ := hbound
      _ = 2 * r ^ (N + 1) / ((N + 1) * (1 - r)) := by
          have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
          field_simp
  · have hm1 : 1 ≤ k + (N + 1) := by omega
    have hmpos : (0 : ℝ) < ((k + (N + 1) : ℕ) : ℝ) := by exact_mod_cast hm1
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hle : 1 / ((k + (N + 1) : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le hNpos
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hab2 : ‖a (k + (N + 1)) - b (k + (N + 1))‖ ≤ 2 / ((N : ℝ) + 1) := by
      calc ‖a (k + (N + 1)) - b (k + (N + 1))‖
          ≤ ‖a (k + (N + 1))‖ + ‖b (k + (N + 1))‖ := norm_sub_le _ _
        _ ≤ 1 / ((k + (N + 1) : ℕ) : ℝ) + 1 / ((k + (N + 1) : ℕ) : ℝ) :=
            add_le_add (ha _ hm1) (hb _ hm1)
        _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_le_add hle hle
        _ = 2 / ((N : ℝ) + 1) := by ring
    calc ‖(a (k + (N + 1)) - b (k + (N + 1))) * z ^ (k + (N + 1))‖
        = ‖a (k + (N + 1)) - b (k + (N + 1))‖ * ‖z‖ ^ (k + (N + 1)) := by
          rw [norm_mul, norm_pow]
      _ ≤ 2 / ((N : ℝ) + 1) * r ^ (k + (N + 1)) :=
          mul_le_mul hab2 (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity)
            (by positivity)
      _ = 2 / ((N : ℝ) + 1) * r ^ (N + 1) * r ^ k := by
          rw [pow_add]
          ring

/-- The Taylor expansion at `0` of a function holomorphic on the open unit disk, in the form
`F(z) = Σ_m (F^{(m)}(0)/m!) z^m` for `|z| < 1`. -/
theorem p2D_hasSum_taylor {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ iteratedDeriv m F 0 / (m.factorial : ℂ) * z ^ m) (F z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hF (mem_ball_zero_iff.2 hz)
  have hfun : (fun m : ℕ ↦ iteratedDeriv m F 0 / (m.factorial : ℂ) * z ^ m) =
      fun m : ℕ ↦ ((m.factorial : ℂ))⁻¹ • (z - 0) ^ m • iteratedDeriv m F 0 := by
    funext m
    rw [sub_zero, smul_eq_mul, smul_eq_mul]
    ring
  rw [hfun]
  exact h

/-- **(eq:coefficient-stability) for two admissible functions.** If `F` and `G` are admissible
and `[t^m] F = [t^m] G` for `1 ≤ m ≤ N`, then for `0 ≤ r₀ < 1` and `|t| ≤ r₀`,
`|F(t) - G(t)| ≤ 2 r₀^{N+1}/((N+1)(1-r₀))`. -/
theorem p2D_coefficient_stability_class {F G : ℂ → ℂ} (hF : HfScalarClass F)
    (hG : HfScalarClass G) (N : ℕ)
    (hFG : ∀ m : ℕ, 1 ≤ m → m ≤ N → iteratedDeriv m F 0 = iteratedDeriv m G 0) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1) {z : ℂ} (hz : ‖z‖ ≤ r₀) :
    ‖F z - G z‖ ≤ 2 * r₀ ^ (N + 1) / ((N + 1) * (1 - r₀)) := by
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr₁
  refine p2D_tail_bound (fun m ↦ iteratedDeriv m F 0 / (m.factorial : ℂ))
    (fun m ↦ iteratedDeriv m G 0 / (m.factorial : ℂ)) N
    (fun m hm ↦ p2D_class_coeff_le hF m hm) (fun m hm ↦ p2D_class_coeff_le hG m hm)
    (fun m hm ↦ ?_) hr₀ hr₁ hz (p2D_hasSum_taylor hF.differentiableOn hz1)
    (p2D_hasSum_taylor hG.differentiableOn hz1)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [iteratedDeriv_zero, hF.map_zero, hG.map_zero]
  · simp only [hFG m hm0 hm]

/-- **(eq:coefficient-stability)** (section 6.4, l.326-330). If `F` is admissible and
`[t^m] F = [t^m] f_y` for `1 ≤ m ≤ N`, then
`sup_{|t| ≤ r₀} |F(t) - f_y(t)| ≤ 2 r₀^{N+1}/((N+1)(1-r₀))`, for every `0 ≤ r₀ < 1` (the paper
has `0 < r₀ < 1/32`); pointwise form and supremum form. -/
theorem p2D_coefficient_stability {K : ℝ} (hK : 0 ≤ K) {F : ℂ → ℂ} (hF : HfScalarClass F)
    (N : ℕ)
    (hN : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      iteratedDeriv m F 0 / (m.factorial : ℂ) = (mayerCoeff m K : ℂ)) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1) :
    (∀ z : ℂ, ‖z‖ ≤ r₀ →
      ‖F z - hfScalar K z‖ ≤ 2 * r₀ ^ (N + 1) / ((N + 1) * (1 - r₀))) ∧
    sSup ((fun z : ℂ ↦ ‖F z - hfScalar K z‖) '' closedBall 0 r₀) ≤
      2 * r₀ ^ (N + 1) / ((N + 1) * (1 - r₀)) := by
  have hpt : ∀ z : ℂ, ‖z‖ ≤ r₀ →
      ‖F z - hfScalar K z‖ ≤ 2 * r₀ ^ (N + 1) / ((N + 1) * (1 - r₀)) := by
    intro z hz
    refine p2D_coefficient_stability_class hF (hfScalar_mem_class hK) N (fun m hm hmN ↦ ?_)
      hr₀ hr₁ hz
    have h1 := hN m hm hmN
    rw [← p2D_hfScalar_taylor hK m] at h1
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    exact (div_left_inj₀ hfac).mp h1
  refine ⟨hpt, csSup_le ?_ ?_⟩
  · exact (nonempty_closedBall.2 hr₀).image _
  · rintro _ ⟨z, hz, rfl⟩
    exact hpt z (mem_closedBall_zero_iff.1 hz)

/-! ### The stability estimates without the contraction hypotheses -/

/-- **(eq:scalar-stability) from a bound on one circle**, without the hypotheses
(eq:boundary-contraction), (eq:boundary-identification). Let `F` be holomorphic on the disk with
`F(0) = 0` and `Re M_F ≥ 0`, and let `|F - f_y| ≤ δ` on the circle `|t| = r₀`, `0 < r₀`. Then
for `r₀ < r < R < 1` and `|t| ≤ r`,
`|F(t) - f_y(t)| ≤ δ^θ [-2 log(1-R)]^{1-θ}`, `θ = log(R/r)/log(R/r₀)`. -/
theorem p2D_interior_bound_of_anchor {K : ℝ} (hK : 0 ≤ K) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0)
    (hre : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re) {r₀ δ : ℝ} (hr₀ : 0 < r₀)
    (hδ : ∀ w : ℂ, ‖w‖ = r₀ → ‖F w - hfScalar K w‖ ≤ δ) {r ρ : ℝ} (hr : r₀ < r)
    (hrρ : r < ρ) (hρ : ρ < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z - hfScalar K z‖ ≤ δ ^ (Real.log (ρ / r) / Real.log (ρ / r₀)) *
      (-2 * Real.log (1 - ρ)) ^ (1 - Real.log (ρ / r) / Real.log (ρ / r₀)) := by
  have hC := hfScalar_mem_class hK
  have hDd : DifferentiableOn ℂ (fun w : ℂ ↦ F w - hfScalar K w) (ball 0 1) :=
    hF.sub hC.differentiableOn
  have hb : ∀ w : ℂ, ‖w‖ = ρ → ‖F w - hfScalar K w‖ ≤ -2 * Real.log (1 - ρ) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by rw [hw]; exact hρ
    have h1 := hfScalar_norm_le hF hF0 hre hw1
    have h2 := hfScalar_norm_le hC.differentiableOn hC.map_zero hC.mag_re_nonneg hw1
    rw [hw] at h1 h2
    calc ‖F w - hfScalar K w‖ ≤ ‖F w‖ + ‖hfScalar K w‖ := norm_sub_le _ _
      _ ≤ -2 * Real.log (1 - ρ) := by linarith
  have hr0 : 0 < r := hr₀.trans hr
  have hsphere : ∀ w : ℂ, ‖w‖ = r →
      ‖F w - hfScalar K w‖ ≤ δ ^ (Real.log (ρ / r) / Real.log (ρ / r₀)) *
        (-2 * Real.log (1 - ρ)) ^ (1 - Real.log (ρ / r) / Real.log (ρ / r₀)) := by
    intro w hw
    have h := hfScalar_three_circles hDd hr₀ (hr.trans hrρ) hρ hδ hb (z := w)
      (by rw [hw]; exact hr.le) (by rw [hw]; exact hrρ.le)
    rwa [hw] at h
  have hdc : DiffContOnCl ℂ (fun w : ℂ ↦ F w - hfScalar K w) (ball 0 r) :=
    (hDd.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (hrρ.trans hρ)))).diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w : ℂ ↦ F w - hfScalar K w)
    isBounded_ball hdc (fun w hw ↦ ?_) ?_
  · rw [frontier_ball _ hr0.ne'] at hw
    exact hsphere w (mem_sphere_zero_iff_norm.1 hw)
  · rw [closure_ball _ hr0.ne']
    exact mem_closedBall_zero_iff.2 hz

/-- **(eq:scalar-endpoint) from a bound on one circle**, without the hypotheses
(eq:boundary-contraction), (eq:boundary-identification). Let `F` be admissible and
`|F - f_y| ≤ δ` on the circle `|t| = r₀`, `0 < r₀`. With `A = log(1/r₀)` and `0 < h < A/2`,
`|3K + F(1⁻) - ψ_{3D}(y, 0)| ≤ h + δ^{θ_h} [-2 log(1 - e^{-h})]^{1-θ_h}`, `θ_h = h/(A - h)`. -/
theorem p2D_zero_field_bound_of_anchor {K : ℝ} (hK : 0 ≤ K) {F : ℂ → ℂ}
    (hF : HfScalarClass F) {r₀ δ : ℝ} (hr₀ : 0 < r₀)
    (hδ : ∀ w : ℂ, ‖w‖ = r₀ → ‖F w - hfScalar K w‖ ≤ δ) {h : ℝ} (hh : 0 < h)
    (hh' : h < Real.log (1 / r₀) / 2) :
    |hfScalarZeroField K F - isoPressure K| ≤
      h + δ ^ (h / (Real.log (1 / r₀) - h)) *
        (-2 * Real.log (1 - Real.exp (-h))) ^ (1 - h / (Real.log (1 / r₀) - h)) := by
  have hA : Real.log (1 / r₀) = -Real.log r₀ := by rw [one_div, Real.log_inv]
  have hr : r₀ < Real.exp (-2 * h) := by
    rw [hA] at hh'
    calc r₀ = Real.exp (Real.log r₀) := (Real.exp_log hr₀).symm
      _ < Real.exp (-2 * h) := Real.exp_lt_exp.2 (by linarith)
  have hrρ : Real.exp (-2 * h) < Real.exp (-h) := Real.exp_lt_exp.2 (by linarith)
  have hρ : Real.exp (-h) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hnorm : ‖((Real.exp (-2 * h) : ℝ) : ℂ)‖ ≤ Real.exp (-2 * h) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbound := p2D_interior_bound_of_anchor hK hF.differentiableOn hF.map_zero
    hF.mag_re_nonneg hr₀ hδ hr hrρ hρ hnorm
  have e1 : Real.log (Real.exp (-h) / Real.exp (-2 * h)) = h := by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  have e2 : Real.log (Real.exp (-h) / r₀) = Real.log (1 / r₀) - h := by
    rw [Real.log_div (Real.exp_pos _).ne' hr₀.ne', Real.log_exp, hA]
    ring
  rw [e1, e2] at hbound
  have hre : |(F ((Real.exp (-2 * h) : ℝ) : ℂ)).re -
      (hfScalar K ((Real.exp (-2 * h) : ℝ) : ℂ)).re| ≤
      ‖F ((Real.exp (-2 * h) : ℝ) : ℂ) - hfScalar K ((Real.exp (-2 * h) : ℝ) : ℂ)‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have h1 := hfScalarRadial_sub_exp_mem hF hh
  have h2 := hfScalarRadial_sub_exp_mem (hfScalar_mem_class hK) hh
  have h3 := abs_le.1 (hre.trans hbound)
  rw [← hfScalarZeroField_hfScalar hK, hfScalarZeroField, hfScalarZeroField, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The bound (eq:coefficient-stability) on the circle `|t| = r₀`, in the form used as an
anchor: if `F` is admissible and `[t^m] F = [t^m] f_y` for `1 ≤ m ≤ N`, then
`|F - f_y| ≤ 2 r₀^{N+1}/((N+1)(1-r₀))` on `|t| = r₀`, for `0 ≤ r₀ < 1`. -/
theorem p2D_coefficient_anchor {K : ℝ} (hK : 0 ≤ K) {F : ℂ → ℂ} (hF : HfScalarClass F)
    (N : ℕ)
    (hN : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      iteratedDeriv m F 0 / (m.factorial : ℂ) = (mayerCoeff m K : ℂ)) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1) (w : ℂ) (hw : ‖w‖ = r₀) :
    ‖F w - hfScalar K w‖ ≤ 2 * r₀ ^ (N + 1) / ((N + 1) * (1 - r₀)) :=
  (p2D_coefficient_stability hK hF N hN hr₀ hr₁).1 w hw.le

/-- **The bound from `N` coefficients in (eq:scalar-stability)** (section 6.4, l.335-338: "its
right hand side can replace `δ` in (eq:scalar-stability) ... without assuming
(eq:boundary-contraction) or (eq:boundary-identification)"). If `F` is admissible and
`[t^m] F = [t^m] f_y` for `1 ≤ m ≤ N`, then for `0 < r₀ < r < R < 1` and `|t| ≤ r`,
`|F(t) - f_y(t)| ≤ δ_N^θ [-2 log(1-R)]^{1-θ}` with `δ_N = 2 r₀^{N+1}/((N+1)(1-r₀))` and
`θ = log(R/r)/log(R/r₀)`. -/
theorem p2D_coefficient_interior_bound {K : ℝ} (hK : 0 ≤ K) {F : ℂ → ℂ}
    (hF : HfScalarClass F) (N : ℕ)
    (hN : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      iteratedDeriv m F 0 / (m.factorial : ℂ) = (mayerCoeff m K : ℂ)) {r₀ r ρ : ℝ}
    (hr₀ : 0 < r₀) (hr : r₀ < r) (hrρ : r < ρ) (hρ : ρ < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z - hfScalar K z‖ ≤
      (2 * r₀ ^ (N + 1) / ((N + 1) * (1 - r₀))) ^ (Real.log (ρ / r) / Real.log (ρ / r₀)) *
        (-2 * Real.log (1 - ρ)) ^ (1 - Real.log (ρ / r) / Real.log (ρ / r₀)) :=
  p2D_interior_bound_of_anchor hK hF.differentiableOn hF.map_zero hF.mag_re_nonneg hr₀
    (p2D_coefficient_anchor hK hF N hN hr₀.le (hr.trans (hrρ.trans hρ))) hr hrρ hρ hz

/-- **The bound from `N` coefficients in (eq:scalar-endpoint)** (section 6.4, l.335-338). If
`F` is admissible and `[t^m] F = [t^m] f_y` for `1 ≤ m ≤ N`, then for `0 < r₀`,
`A = log(1/r₀)` and `0 < h < A/2`,
`|3K + F(1⁻) - ψ_{3D}(y, 0)| ≤ h + δ_N^{θ_h} [-2 log(1 - e^{-h})]^{1-θ_h}` with
`δ_N = 2 r₀^{N+1}/((N+1)(1-r₀))` and `θ_h = h/(A - h)`. No contraction hypothesis. -/
theorem p2D_coefficient_zero_field_bound {K : ℝ} (hK : 0 ≤ K) {F : ℂ → ℂ}
    (hF : HfScalarClass F) (N : ℕ)
    (hN : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      iteratedDeriv m F 0 / (m.factorial : ℂ) = (mayerCoeff m K : ℂ)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {h : ℝ} (hh : 0 < h) (hh' : h < Real.log (1 / r₀) / 2) :
    |hfScalarZeroField K F - isoPressure K| ≤
      h + (2 * r₀ ^ (N + 1) / ((N + 1) * (1 - r₀))) ^ (h / (Real.log (1 / r₀) - h)) *
        (-2 * Real.log (1 - Real.exp (-h))) ^ (1 - h / (Real.log (1 / r₀) - h)) := by
  have hr₁ : r₀ < 1 := by
    have hpos : 0 < Real.log (1 / r₀) := by linarith
    have h1 : 1 < 1 / r₀ := by
      by_contra hcon
      have := Real.log_nonpos (by positivity) (not_lt.mp hcon)
      linarith
    rw [lt_div_iff₀ hr₀] at h1
    linarith
  exact p2D_zero_field_bound_of_anchor hK hF hr₀
    (p2D_coefficient_anchor hK hF N hN hr₀.le hr₁) hh hh'

end Ising3D
