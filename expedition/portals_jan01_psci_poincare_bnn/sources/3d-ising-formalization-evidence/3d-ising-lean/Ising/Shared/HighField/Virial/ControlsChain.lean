import Ising.Shared.HighField.Virial.Definitions

/-!
# The scalar block equation: the chain density (stage K7, one-dimensional control)

With `w = e^{-2K}`, `P(z) = (1 - z)² + 4zw²`, `s = √P` (principal branch, near `z = 0`), the
transfer eigenvalue is `μ = (1 + z + s)/2` and the density is `r = z μ'/μ`.  The algebra:
`(1 - 2r) s = 1 - z`, hence `r(1 - r) s² = w² z` and `1 + 4(β - 1) r (1 - r) = ((1 + z)/s)²`
(`β w² = 1`), whose principal square root near `z = 0` is `(1 + z)/s`; so
`A₁(r) = (1 - 2r + (1 + z)/s)/2 = 1/s` and `r = w² z A₁(r)²/(1 - r)`.
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- A function continuous at `0` with positive real part there has positive real part nearby. -/
theorem blockEq_ctrl_eventually_re_pos {g : ℂ → ℂ} (hg : ContinuousAt g 0)
    (h0 : 0 < (g 0).re) : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (g z).re :=
  (Complex.continuous_re.continuousAt.comp hg).eventually (lt_mem_nhds h0)

/-- The algebraic core of the chain density: from `s² = P`, `t s = 1` (`t = P^{-1/2}`),
`β w² = 1` and the formula for `r = z μ'/μ`, the density solves the scalar equation of the
chain. -/
theorem blockEq_ctrl_chain_algebra {w z S T r β : ℂ}
    (hS2 : S ^ 2 = (1 - z) ^ 2 + 4 * z * w ^ 2) (hT : T * S = 1) (hβ : β * w ^ 2 = 1)
    (hμ : 1 + z + S ≠ 0) (hD : S + 1 - z ≠ 0)
    (hr : r = z * ((1 + 1 / 2 * T * (-2 * (1 - z) + 4 * w ^ 2)) / 2) / ((1 + z + S) / 2))
    (hroot : (((1 + z) / S) ^ 2) ^ (1 / 2 : ℂ) = (1 + z) / S) :
    r = w ^ 2 * z *
        ((1 - 2 * r + (1 + 4 * (β - 1) * r * (1 - r)) ^ (1 / 2 : ℂ)) / 2) ^ 2 / (1 - r) := by
  have hS : S ≠ 0 := right_ne_zero_of_mul_eq_one hT
  have hμ2 : (1 + z + S) / 2 ≠ 0 := div_ne_zero hμ two_ne_zero
  have hr' : r * (2 * S * (1 + z + S)) = z * (2 * S + (-2 * (1 - z) + 4 * w ^ 2)) := by
    rw [hr, div_mul_eq_mul_div, div_eq_iff hμ2]
    linear_combination (z * (1 + z + S) * (-2 * (1 - z) + 4 * w ^ 2) / 2) * hT
  have h1 : (1 - 2 * r) * S = 1 - z := by
    have key : (1 - 2 * r) * S * (1 + z + S) = (1 - z) * (1 + z + S) := by
      linear_combination (-1) * hr' + hS2
    exact mul_right_cancel₀ hμ key
  have h2 : r * (1 - r) * S ^ 2 = w ^ 2 * z := by
    linear_combination (-(1 / 4)) * ((1 - 2 * r) * S + (1 - z)) * h1 + (1 / 4) * hS2
  have h3 : 1 + 4 * (β - 1) * r * (1 - r) = ((1 + z) / S) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hS)]
    linear_combination 4 * (β - 1) * h2 + hS2 + 4 * z * hβ
  have h1r : 1 - r ≠ 0 := by
    intro h
    apply hD
    have hr1 : r = 1 := by linear_combination -h
    rw [hr1] at h1
    linear_combination (-1) * h1
  have hA : (1 - 2 * r + (1 + z) / S) / 2 = 1 / S := by
    rw [div_eq_div_iff two_ne_zero hS, add_mul, div_mul_cancel₀ _ hS]
    linear_combination h1
  rw [h3, hroot, hA, eq_div_iff h1r, one_div, inv_pow, ← div_eq_mul_inv,
    eq_div_iff (pow_ne_zero 2 hS)]
  exact h2

/-- **The chain density, every real coupling.** With `w = e^{-2K}`, `a = w²`, `β = w⁻²`,
`A₁(ρ) = (1 - 2ρ + √(1 + 4(β-1)ρ(1-ρ)))/2`: the density `ρ = z μ'(z)/μ(z)` of
`μ(z) = (1 + z + √((1-z)² + 4zw²))/2` satisfies `ρ = a z A₁(ρ)²/(1 - ρ)` near `z = 0`.  The
sign of `K` plays no role. -/
theorem blockEq_ctrl_chain_density (K : ℝ) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      let w : ℂ := (Real.exp (-2 * K) : ℂ)
      let μ : ℂ → ℂ := fun z ↦ (1 + z + ((1 - z) ^ 2 + 4 * z * w ^ 2) ^ (1 / 2 : ℂ)) / 2
      let r : ℂ := z * deriv μ z / μ z
      r = w ^ 2 * z *
          ((1 - 2 * r +
            (1 + 4 * ((blockRed_beta K : ℂ) - 1) * r * (1 - r)) ^ (1 / 2 : ℂ)) / 2) ^ 2 /
        (1 - r) := by
  set w0 : ℂ := (Real.exp (-2 * K) : ℂ) with hw0
  set P : ℂ → ℂ := fun z ↦ (1 - z) ^ 2 + 4 * z * w0 ^ 2 with hP
  have hP0 : P 0 = 1 := by simp [hP]
  have hPc : ContinuousAt P 0 := by
    rw [hP]
    fun_prop
  have hs0 : P 0 ^ (1 / 2 : ℂ) = 1 := by rw [hP0, Complex.one_cpow]
  have hsc : ContinuousAt (fun z ↦ P z ^ (1 / 2 : ℂ)) 0 :=
    hPc.cpow continuousAt_const (by rw [hP0]; exact Complex.one_mem_slitPlane)
  have hβ : (blockRed_beta K : ℂ) * w0 ^ 2 = 1 := by
    rw [hw0, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    unfold blockRed_beta
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    have h0 : 4 * K + ((2 : ℕ) : ℝ) * (-2 * K) = 0 := by
      push_cast
      ring
    rw [h0, Real.exp_zero, Complex.ofReal_one]
  have hA : ∀ᶠ z in 𝓝 (0 : ℂ), P z ∈ Complex.slitPlane :=
    hPc.eventually (Complex.isOpen_slitPlane.mem_nhds (by
      rw [hP0]
      exact Complex.one_mem_slitPlane))
  have hB : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (1 + z + P z ^ (1 / 2 : ℂ)).re :=
    blockEq_ctrl_eventually_re_pos (g := fun z ↦ 1 + z + P z ^ (1 / 2 : ℂ))
      ((continuousAt_const.add continuousAt_id).add hsc) (by
        rw [hs0]
        norm_num)
  have hC : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (P z ^ (1 / 2 : ℂ) + 1 - z).re :=
    blockEq_ctrl_eventually_re_pos (g := fun z ↦ P z ^ (1 / 2 : ℂ) + 1 - z)
      ((hsc.add continuousAt_const).sub continuousAt_id) (by
        rw [hs0]
        norm_num)
  have hE : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < ((1 + z) / P z ^ (1 / 2 : ℂ)).re :=
    blockEq_ctrl_eventually_re_pos (g := fun z ↦ (1 + z) / P z ^ (1 / 2 : ℂ))
      ((continuousAt_const.add continuousAt_id).div hsc (by rw [hs0]; exact one_ne_zero)) (by
        rw [hs0]
        norm_num)
  filter_upwards [hA, hB, hC, hE] with z hAz hBz hCz hEz
  intro w μ r
  have hPz : P z ≠ 0 := Complex.slitPlane_ne_zero hAz
  have hS2 : (P z ^ (1 / 2 : ℂ)) ^ 2 = (1 - z) ^ 2 + 4 * z * w0 ^ 2 := by
    rw [one_div]
    exact Complex.cpow_ofNat_inv_pow (P z) 2
  have hT : P z ^ ((1 / 2 : ℂ) - 1) * P z ^ (1 / 2 : ℂ) = 1 := by
    rw [Complex.cpow_sub _ _ hPz, Complex.cpow_one, div_mul_eq_mul_div, ← sq, hS2]
    exact div_self hPz
  have hPd : HasDerivAt P (-2 * (1 - z) + 4 * w0 ^ 2) z := by
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    have h2 : HasDerivAt (fun z : ℂ ↦ 4 * z * w0 ^ 2) (4 * w0 ^ 2) z := by
      simpa using ((hasDerivAt_id z).const_mul 4).mul_const (w0 ^ 2)
    have h3 := (h1.pow 2).add h2
    convert h3 using 1
    ring
  have hsd := hPd.cpow_const (c := (1 / 2 : ℂ)) hAz
  have hμd : HasDerivAt μ
      ((1 + 1 / 2 * P z ^ ((1 / 2 : ℂ) - 1) * (-2 * (1 - z) + 4 * w0 ^ 2)) / 2) z :=
    (((hasDerivAt_id z).const_add 1).add hsd).div_const 2
  have hr : r = z * ((1 + 1 / 2 * P z ^ ((1 / 2 : ℂ) - 1) * (-2 * (1 - z) + 4 * w0 ^ 2)) / 2) /
      ((1 + z + P z ^ (1 / 2 : ℂ)) / 2) := by
    change z * deriv μ z / μ z = _
    rw [hμd.deriv]
  have hroot : (((1 + z) / P z ^ (1 / 2 : ℂ)) ^ 2) ^ (1 / 2 : ℂ) = (1 + z) / P z ^ (1 / 2 : ℂ) := by
    rw [one_div]
    exact Complex.sq_cpow_two_inv (by rwa [one_div] at hEz)
  exact blockEq_ctrl_chain_algebra hS2 hT hβ (fun h ↦ by rw [h] at hBz; simp at hBz)
    (fun h ↦ by rw [h] at hCz; simp at hCz) hr hroot

end

end Ising3D
