import Ising.PaperII.Pressure.Analyticity.Series
import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.PaperII.Moments.Recovery.Main

/-!
# Paper II, stage P2M: the zero-field susceptibilities `χ_2` and `χ_4`

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix C
(`appendices/C-series-expansions.tex`) l.11-42, audit entries C.08 (eq:ht-cumulants) and C.09
(eq:chi4-moments). The reduced susceptibilities at zero field are
`χ_j = ∂_h^j ψ_{3D}(y, h)` at `h = 0`, at fixed `K`; here `iteratedDeriv j` of the pressure in the
field.

* `p2M_field_derivs`: if `u' = 1 - u²`, `u(0) = 0` and `Φ' = u (1 + 2 𝓑(ξ₀(1 - u²)))` near `0`,
  then `Φ''(0) = 1 + 2 𝓑(ξ₀)` and `Φ''''(0) = -2 (1 + 2 𝓑(ξ₀)) - 12 ξ₀ 𝓑'(ξ₀)`;
* `p2M_cumulants`: the two formulas for every function of the form (eq:field),
  `Φ(h) = Λ(h) - Σ_n (b_n/n) (ξ₀ sech² h)^n` with `Λ' = tanh`, when `ξ₀` is inside the disk of
  convergence of `Σ b_n ξ^n`; over `ℝ` and over `ℂ`;
* `p2M_B_norm_le`: `|B_n(y)| ≤ 1686^n` for `|y| ≤ 3/2` (from the library's height bound);
* `p2M_chi_of_radius`, `p2M_ht_cumulants` (real couplings `K ≥ 0`), `p2M_chi_complex_of_radius`,
  `p2M_ht_cumulants_complex` (the complex neighbourhood of `K = h = 0`).
-/

open Filter Topology Metric
open Polynomial (aeval)

set_option autoImplicit false

namespace Ising3D

/-! ### The derivatives in the field at `h = 0` -/

section general

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Derivatives at zero field.** Let `u' = 1 - u²` near `0` with `u(0) = 0` (so `u = tanh h`), let
`𝓑` be analytic at `ξ₀`, and let `Φ'(h) = u(h) (1 + 2 𝓑(ξ₀ (1 - u(h)²)))` near `0`. Then
`Φ'(0) = Φ'''(0) = 0`, `Φ''(0) = 1 + 2 𝓑(ξ₀)` and
`Φ''''(0) = -2 (1 + 2 𝓑(ξ₀)) - 12 ξ₀ 𝓑'(ξ₀)`. -/
theorem p2M_field_derivs (u Φ 𝓑 : 𝕜 → 𝕜) (ξ₀ : 𝕜) (h𝓑 : AnalyticAt 𝕜 𝓑 ξ₀) (hu0 : u 0 = 0)
    (hu : ∀ᶠ h in 𝓝 (0 : 𝕜), HasDerivAt u (1 - u h ^ 2) h)
    (hΦ : ∀ᶠ h in 𝓝 (0 : 𝕜), HasDerivAt Φ (u h * (1 + 2 * 𝓑 (ξ₀ * (1 - u h ^ 2)))) h) :
    iteratedDeriv 1 Φ 0 = 0 ∧ iteratedDeriv 2 Φ 0 = 1 + 2 * 𝓑 ξ₀ ∧ iteratedDeriv 3 Φ 0 = 0 ∧
      iteratedDeriv 4 Φ 0 = -2 * (1 + 2 * 𝓑 ξ₀) - 12 * ξ₀ * deriv 𝓑 ξ₀ := by
  obtain ⟨B1, hB1⟩ : ∃ B1, B1 = deriv 𝓑 := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2, B2 = deriv B1 := ⟨_, rfl⟩
  have hξc : Tendsto (fun h ↦ ξ₀ * (1 - u h ^ 2)) (𝓝 0) (𝓝 ξ₀) := by
    have h1 := (((hu.self_of_nhds.continuousAt.tendsto).pow 2).const_sub 1).const_mul ξ₀
    rwa [hu0, zero_pow two_ne_zero, sub_zero, mul_one] at h1
  have han : ∀ᶠ z in 𝓝 ξ₀, HasDerivAt 𝓑 (B1 z) z ∧ HasDerivAt B1 (B2 z) z ∧
      DifferentiableAt 𝕜 B2 z := by
    filter_upwards [h𝓑.eventually_analyticAt] with z hz
    rw [hB2, hB1]
    exact ⟨hz.differentiableAt.hasDerivAt, hz.deriv.differentiableAt.hasDerivAt,
      hz.deriv.deriv.differentiableAt⟩
  have hξ : ∀ᶠ h in 𝓝 (0 : 𝕜), HasDerivAt (fun h ↦ ξ₀ * (1 - u h ^ 2))
      (-2 * ξ₀ * u h * (1 - u h ^ 2)) h := by
    filter_upwards [hu] with h hh
    refine (((hh.fun_pow 2).const_sub 1).const_mul ξ₀).congr_deriv ?_
    push_cast
    ring
  have hcomp : ∀ (f : 𝕜 → 𝕜) (f' h : 𝕜), HasDerivAt f f' (ξ₀ * (1 - u h ^ 2)) →
      HasDerivAt (fun h ↦ ξ₀ * (1 - u h ^ 2)) (-2 * ξ₀ * u h * (1 - u h ^ 2)) h →
      HasDerivAt (fun h ↦ f (ξ₀ * (1 - u h ^ 2))) (f' * (-2 * ξ₀ * u h * (1 - u h ^ 2))) h :=
    fun f f' h h1 h2 ↦ p2M_hasDerivAt_comp f _ _ _ _ h h1 h2 rfl
  have hB : ∀ᶠ h in 𝓝 (0 : 𝕜),
      HasDerivAt (fun h ↦ 𝓑 (ξ₀ * (1 - u h ^ 2)))
        (B1 (ξ₀ * (1 - u h ^ 2)) * (-2 * ξ₀ * u h * (1 - u h ^ 2))) h ∧
      HasDerivAt (fun h ↦ B1 (ξ₀ * (1 - u h ^ 2)))
        (B2 (ξ₀ * (1 - u h ^ 2)) * (-2 * ξ₀ * u h * (1 - u h ^ 2))) h := by
    filter_upwards [hξ, hξc.eventually han] with h h1 h2
    exact ⟨hcomp 𝓑 _ h h2.1 h1, hcomp B1 _ h h2.2.1 h1⟩
  -- the first three derivatives near `0`
  set P : 𝕜 → 𝕜 := fun h ↦ 1 + 2 * 𝓑 (ξ₀ * (1 - u h ^ 2)) -
    4 * ξ₀ * u h ^ 2 * B1 (ξ₀ * (1 - u h ^ 2)) with hP
  set R : 𝕜 → 𝕜 := fun h ↦ -2 * P h + (1 - u h ^ 2) *
    (-12 * ξ₀ * B1 (ξ₀ * (1 - u h ^ 2)) + 8 * ξ₀ ^ 2 * u h ^ 2 * B2 (ξ₀ * (1 - u h ^ 2))) with hR
  have e1 : deriv Φ =ᶠ[𝓝 0] fun h ↦ u h * (1 + 2 * 𝓑 (ξ₀ * (1 - u h ^ 2))) :=
    hΦ.mono fun h hh ↦ hh.deriv
  have e2 : deriv (deriv Φ) =ᶠ[𝓝 0] fun h ↦ (1 - u h ^ 2) * P h := by
    refine e1.deriv.trans ?_
    filter_upwards [hu, hB] with h h1 h2
    have h3 := (h1.fun_mul ((h2.1.const_mul 2).const_add 1)).deriv
    rw [h3, hP]
    ring
  have e3 : deriv (deriv (deriv Φ)) =ᶠ[𝓝 0] fun h ↦ u h * ((1 - u h ^ 2) * R h) := by
    refine e2.deriv.trans ?_
    filter_upwards [hu, hB] with h h1 h2
    have h3 : HasDerivAt P (u h * (1 - u h ^ 2) * (-12 * ξ₀ * B1 (ξ₀ * (1 - u h ^ 2)) +
        8 * ξ₀ ^ 2 * u h ^ 2 * B2 (ξ₀ * (1 - u h ^ 2)))) h := by
      have h4 := ((h2.1.const_mul 2).const_add 1).fun_sub
        (((h1.fun_pow 2).const_mul (4 * ξ₀)).fun_mul h2.2)
      refine h4.congr_deriv ?_
      push_cast
      ring
    have h5 := (((h1.fun_pow 2).const_sub 1).fun_mul h3).deriv
    rw [h5, hR]
    push_cast
    ring
  have hR0 : R 0 = -2 * (1 + 2 * 𝓑 ξ₀) - 12 * ξ₀ * B1 ξ₀ := by
    simp only [hR, hP, hu0]
    ring_nf
  have hd4 : HasDerivAt (fun h ↦ u h * ((1 - u h ^ 2) * R h)) (R 0) 0 := by
    have h1 := hu.self_of_nhds
    have h2 := hB.self_of_nhds
    have h3 : DifferentiableAt 𝕜 (fun h ↦ B2 (ξ₀ * (1 - u h ^ 2))) 0 := by
      have h4 := (hξc.eventually han).self_of_nhds.2.2
      exact h4.comp (0 : 𝕜) hξ.self_of_nhds.differentiableAt
    have hu1 := h1.differentiableAt
    have hb0 := h2.1.differentiableAt
    have hb1 := h2.2.differentiableAt
    have hPd : DifferentiableAt 𝕜 P 0 :=
      ((hb0.const_mul 2).const_add 1).fun_sub (((hu1.fun_pow 2).const_mul (4 * ξ₀)).fun_mul hb1)
    have hRd : DifferentiableAt 𝕜 R 0 :=
      (hPd.const_mul (-2)).fun_add (((hu1.fun_pow 2).const_sub 1).fun_mul
        ((hb1.const_mul (-12 * ξ₀)).fun_add
          (((hu1.fun_pow 2).const_mul (8 * ξ₀ ^ 2)).fun_mul h3)))
    have h5 : DifferentiableAt 𝕜 (fun h ↦ (1 - u h ^ 2) * R h) 0 := by fun_prop
    refine (h1.fun_mul h5.hasDerivAt).congr_deriv ?_
    rw [hu0]
    ring
  have i1 : iteratedDeriv 1 Φ = deriv Φ := iteratedDeriv_one
  have i2 : iteratedDeriv 2 Φ = deriv (deriv Φ) := by rw [iteratedDeriv_succ, i1]
  have i3 : iteratedDeriv 3 Φ = deriv (deriv (deriv Φ)) := by rw [iteratedDeriv_succ, i2]
  have i4 : iteratedDeriv 4 Φ = deriv (deriv (deriv (deriv Φ))) := by rw [iteratedDeriv_succ, i3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [i1, e1.self_of_nhds]
    simp only [hu0, zero_mul]
  · rw [i2, e2.self_of_nhds]
    simp only [hP, hu0]
    ring_nf
  · rw [i3, e3.self_of_nhds]
    simp only [hu0, zero_mul]
  · rw [i4, e3.deriv_eq, hd4.deriv, hR0, hB1]

/-- **The formulas for `χ_2` and `χ_4` from a series of the form (eq:field)** (appendix C,
l.36-42). Let `‖b_n‖ r^n ≤ C` for `n ≥ 1` (`b_n` is written `b (n - 1)`) and `‖ξ₀‖ < r`; put
`𝓑(ξ) = Σ_{n ≥ 1} b_n ξ^n`. Let `u(0) = 0`, `u' = 1 - u²` and `Λ' = u` near `0`, `u`, `Λ` analytic
at `0`, and let `Φ(h) = Λ(h) - Σ_{n ≥ 1} (b_n/n) (ξ₀ (1 - u(h)²))^n` near `0`. Then `Φ` is
analytic at `0`, `𝓑` is differentiable at `ξ₀`, and
`Φ''(0) = 1 + 2 Σ_n b_n ξ₀^n = 1 + 2 𝓑(ξ₀)`,
`Φ''''(0) = -2 - 4 Σ_n (3n + 1) b_n ξ₀^n = -2 Φ''(0) - 12 ξ₀ 𝓑'(ξ₀)`. -/
theorem p2M_cumulants (b : ℕ → 𝕜) (r C : ℝ) (hb : ∀ n, ‖b n‖ * r ^ (n + 1) ≤ C) (ξ₀ : 𝕜)
    (hξ : ‖ξ₀‖ < r) (u Λ Φ : 𝕜 → 𝕜) (hu0 : u 0 = 0) (hua : AnalyticAt 𝕜 u 0)
    (hΛa : AnalyticAt 𝕜 Λ 0) (hu : ∀ᶠ h in 𝓝 (0 : 𝕜), HasDerivAt u (1 - u h ^ 2) h)
    (hΛ : ∀ᶠ h in 𝓝 (0 : 𝕜), HasDerivAt Λ (u h) h)
    (hΦ : ∀ᶠ h in 𝓝 (0 : 𝕜), Φ h = Λ h - ∑' n : ℕ, b n / ((n : 𝕜) + 1) *
      (ξ₀ * (1 - u h ^ 2)) ^ (n + 1)) :
    AnalyticAt 𝕜 Φ 0 ∧
    DifferentiableAt 𝕜 (fun ξ ↦ ∑' n : ℕ, ξ ^ (n + 1) * b n) ξ₀ ∧
    (Summable fun n : ℕ ↦ ‖ξ₀ ^ (n + 1) * b n‖) ∧
    (Summable fun n : ℕ ↦ ‖(3 * ((n : 𝕜) + 1) + 1) * (ξ₀ ^ (n + 1) * b n)‖) ∧
    iteratedDeriv 2 Φ 0 = 1 + 2 * ∑' n : ℕ, ξ₀ ^ (n + 1) * b n ∧
    iteratedDeriv 4 Φ 0 = -2 - 4 * ∑' n : ℕ, (3 * ((n : 𝕜) + 1) + 1) * (ξ₀ ^ (n + 1) * b n) ∧
    iteratedDeriv 4 Φ 0 = -2 * iteratedDeriv 2 Φ 0 -
      12 * ξ₀ * deriv (fun ξ ↦ ∑' n : ℕ, ξ ^ (n + 1) * b n) ξ₀ := by
  have hr : 0 < r := (norm_nonneg ξ₀).trans_lt hξ
  have hC : 0 ≤ C := le_trans (by positivity) (hb 0)
  -- the three series `Σ b_n ξ^{n-1}`, `Σ b_n ξ^n` and `Σ (b_n/n) ξ^n`
  set c : ℕ → 𝕜 := fun n ↦ if n = 0 then 0 else b (n - 1) with hc
  set d : ℕ → 𝕜 := fun n ↦ if n = 0 then 0 else b (n - 1) / (n : 𝕜) with hd
  have hcs : ∀ n, c (n + 1) = b n := fun n ↦ by
    simp only [hc, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hds : ∀ n, d (n + 1) = b n / ((n : 𝕜) + 1) := fun n ↦ by
    simp only [hd, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_succ]
  have hcb : ∀ n, ‖c n‖ * r ^ n ≤ C := by
    intro n
    rcases n with _ | n
    · simpa [hc] using hC
    · rw [hcs]
      exact hb n
  have hdb : ∀ n, ‖d n‖ * r ^ n ≤ C := by
    intro n
    rcases n with _ | n
    · simpa [hd] using hC
    · rw [hds, norm_div]
      refine le_trans (mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) ?_)
        (by positivity)) (hb n)
      rw [← Nat.cast_succ, RCLike.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hball : ∀ᶠ ξ in 𝓝 ξ₀, ‖ξ‖ < r := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hξ)] with ξ h
    exact mem_ball_zero_iff.1 h
  have hBser : ∀ ξ : 𝕜, ‖ξ‖ < r → ∑' n : ℕ, ξ ^ (n + 1) * b n = p2M_ser c ξ := by
    intro ξ h
    rw [p2M_ser, (p2M_ser_summable c r C hcb ξ h).of_norm.tsum_eq_zero_add]
    simp only [hcs]
    simp only [hc, ↓reduceIte, zero_mul, zero_add]
    exact tsum_congr fun n ↦ mul_comm _ _
  have hFser : ∀ ξ : 𝕜, ‖ξ‖ < r →
      ∑' n : ℕ, b n / ((n : 𝕜) + 1) * ξ ^ (n + 1) = p2M_ser d ξ := by
    intro ξ h
    rw [p2M_ser, (p2M_ser_summable d r C hdb ξ h).of_norm.tsum_eq_zero_add]
    simp only [hds]
    simp only [hd, ↓reduceIte, zero_mul, zero_add]
  have hBev : (fun ξ ↦ ∑' n : ℕ, ξ ^ (n + 1) * b n) =ᶠ[𝓝 ξ₀] p2M_ser c := hball.mono hBser
  have hBan : AnalyticAt 𝕜 (fun ξ ↦ ∑' n : ℕ, ξ ^ (n + 1) * b n) ξ₀ :=
    (p2M_ser_analytic c r C hr hcb ξ₀ (mem_ball_zero_iff.2 hξ)).congr hBev.symm
  have hξc : Tendsto (fun h ↦ ξ₀ * (1 - u h ^ 2)) (𝓝 0) (𝓝 ξ₀) := by
    have h1 := (((hu.self_of_nhds.continuousAt.tendsto).pow 2).const_sub 1).const_mul ξ₀
    rwa [hu0, zero_pow two_ne_zero, sub_zero, mul_one] at h1
  have hΦ2 : Φ =ᶠ[𝓝 0] fun h ↦ Λ h - p2M_ser d (ξ₀ * (1 - u h ^ 2)) := by
    filter_upwards [hΦ, hξc.eventually hball] with h h1 h2
    rw [h1, hFser _ h2]
  -- analyticity of `Φ`
  have hΦan : AnalyticAt 𝕜 Φ 0 := by
    refine AnalyticAt.congr ?_ hΦ2.symm
    refine hΛa.fun_sub ?_
    have h1 : AnalyticAt 𝕜 (fun h ↦ ξ₀ * (1 - u h ^ 2)) 0 := by fun_prop
    exact p2M_analyticAt_comp (p2M_ser d) _ ξ₀ 0
      (p2M_ser_analytic d r C hr hdb ξ₀ (mem_ball_zero_iff.2 hξ)) h1
      (by rw [hu0, zero_pow two_ne_zero, sub_zero, mul_one])
  -- the derivative of `Φ`
  have hΦd : ∀ᶠ h in 𝓝 (0 : 𝕜), HasDerivAt Φ
      (u h * (1 + 2 * ∑' n : ℕ, (ξ₀ * (1 - u h ^ 2)) ^ (n + 1) * b n)) h := by
    filter_upwards [hΦ2.eventuallyEq_nhds, hξc.eventually hball, hu, hΛ] with h h1 h2 h3 h4
    refine HasDerivAt.congr_of_eventuallyEq ?_ h1
    have h5 := (p2M_ser_hasDerivAt d r C hr hdb _ h2).2
    have h6 : HasDerivAt (fun h ↦ ξ₀ * (1 - u h ^ 2)) (-2 * ξ₀ * u h * (1 - u h ^ 2)) h := by
      refine (((h3.fun_pow 2).const_sub 1).const_mul ξ₀).congr_deriv ?_
      push_cast
      ring
    have h7 : HasDerivAt (fun h ↦ p2M_ser d (ξ₀ * (1 - u h ^ 2)))
        ((∑' n : ℕ, ((n : 𝕜) + 1) * d (n + 1) * (ξ₀ * (1 - u h ^ 2)) ^ n) *
          (-2 * ξ₀ * u h * (1 - u h ^ 2))) h :=
      p2M_hasDerivAt_comp (p2M_ser d) _ _ _ _ h h5 h6 rfl
    refine (h4.fun_sub h7).congr_deriv ?_
    have h8 : ∑' n : ℕ, (ξ₀ * (1 - u h ^ 2)) ^ (n + 1) * b n = (ξ₀ * (1 - u h ^ 2)) *
        ∑' n : ℕ, ((n : 𝕜) + 1) * d (n + 1) * (ξ₀ * (1 - u h ^ 2)) ^ n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hn : (n : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [hds, mul_div_cancel₀ _ hn]
      ring
    rw [h8]
    ring
  obtain ⟨-, hχ2, -, hχ4⟩ := p2M_field_derivs u Φ (fun ξ ↦ ∑' n : ℕ, ξ ^ (n + 1) * b n) ξ₀ hBan
    hu0 hu hΦd
  -- the sums
  have hs1 : Summable fun n : ℕ ↦ ‖ξ₀ ^ (n + 1) * b n‖ := by
    have h1 := (summable_nat_add_iff 1).2 (p2M_ser_summable c r C hcb ξ₀ hξ)
    refine h1.congr fun n ↦ ?_
    rw [hcs, mul_comm]
  obtain ⟨hs2, hder⟩ := p2M_ser_hasDerivAt c r C hr hcb ξ₀ hξ
  have hs3 : Summable fun n : ℕ ↦ ((n : 𝕜) + 1) * (ξ₀ ^ (n + 1) * b n) := by
    refine (hs2.mul_left ξ₀).congr fun n ↦ ?_
    rw [hcs]
    ring
  have hder2 : ξ₀ * deriv (fun ξ ↦ ∑' n : ℕ, ξ ^ (n + 1) * b n) ξ₀ =
      ∑' n : ℕ, ((n : 𝕜) + 1) * (ξ₀ ^ (n + 1) * b n) := by
    rw [hBev.deriv_eq, hder.deriv, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hcs]
    ring
  have hs4 : Summable fun n : ℕ ↦ (3 * ((n : 𝕜) + 1) + 1) * (ξ₀ ^ (n + 1) * b n) := by
    refine ((hs3.mul_left 3).add hs1.of_norm).congr fun n ↦ ?_
    ring
  refine ⟨hΦan, hBan.differentiableAt, hs1, hs4.norm, hχ2, ?_, ?_⟩
  · have h1 : ∑' n : ℕ, (3 * ((n : 𝕜) + 1) + 1) * (ξ₀ ^ (n + 1) * b n) =
        3 * ∑' n : ℕ, ((n : 𝕜) + 1) * (ξ₀ ^ (n + 1) * b n) + ∑' n : ℕ, ξ₀ ^ (n + 1) * b n := by
      rw [← tsum_mul_left, ← (hs3.mul_left 3).tsum_add hs1.of_norm]
      exact tsum_congr fun n ↦ by ring
    rw [hχ4, h1, ← hder2]
    ring
  · rw [hχ4, hχ2]

end general

/-! ### A bound for `B_n` near `|y| = 3/2` -/

/-- For complex `|y| ≤ 3/2` and `n ≥ 1`: `|B_n(y)| ≤ 1686^n`. This follows from the library's bound
`|[y^k] B_n| ≤ (2/11) (999/4)^n` and `deg B_n ≤ 2n`. (Appendix B proves the sharper `227^n`; any
bound `C^n` gives a neighbourhood of `K = h = 0`, which is all that (eq:ht-cumulants) needs.) -/
theorem p2M_B_norm_le (y : ℂ) (hy : ‖y‖ ≤ 3 / 2) (n : ℕ) (hn : 1 ≤ n) :
    ‖aeval y (exAE_B n)‖ ≤ 1686 ^ n := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (exAE_height_divisibility n hn).2)]
  have hterm : ∀ k ∈ Finset.range (2 * n + 1), ‖(exAE_B n).coeff k • y ^ k‖ ≤
      2 / 11 * (999 / 4) ^ n * (9 / 4) ^ n := by
    intro k hk
    have hk2 : k ≤ 2 * n := by
      have := Finset.mem_range.1 hk
      omega
    have h1 := (exAF_main_J106 n hn k).1
    have h2 : ‖y‖ ^ k ≤ (9 / 4) ^ n := by
      calc ‖y‖ ^ k ≤ (3 / 2) ^ k := pow_le_pow_left₀ (norm_nonneg y) hy k
        _ ≤ (3 / 2) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) hk2
        _ = (9 / 4) ^ n := by rw [pow_mul]; norm_num
    rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : ((2 * n + 1 : ℕ) : ℝ) * (2 / 11) ≤ 3 ^ n := by
    have h4 : ((n : ℝ) + 1) ≤ 2 ^ n := by
      exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
    have h5 : (2 : ℝ) ^ n ≤ 3 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    push_cast
    linarith
  calc ((2 * n + 1 : ℕ) : ℝ) * (2 / 11 * (999 / 4) ^ n * (9 / 4) ^ n)
      = ((2 * n + 1 : ℕ) : ℝ) * (2 / 11) * ((999 / 4) ^ n * (9 / 4) ^ n) := by ring
    _ ≤ 3 ^ n * ((999 / 4) ^ n * (9 / 4) ^ n) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (3 * (999 / 4 * (9 / 4))) ^ n := by rw [mul_pow, mul_pow]
    _ ≤ 1686 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n

/-! ### Real couplings -/

/-- The reduced susceptibility at zero field, `χ_j = ∂_h^j ψ_{3D}(y, h)` at `h = 0`, with the
derivatives taken in the reduced field at fixed `K` (appendix C, l.21-23). -/
noncomputable def p2M_chi (j : ℕ) (K : ℝ) : ℝ :=
  iteratedDeriv j (fun h : ℝ ↦ pressure (fun _ ↦ K) h) 0

/-- `1/cosh² h = 1 - tanh² h`. -/
theorem p2M_sech_sq (h : ℝ) : 1 / Real.cosh h ^ 2 = 1 - Real.tanh h ^ 2 := by
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have h1 := Real.cosh_sq h
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq
    (pow_ne_zero 2 hc)]
  linarith

/-- **(eq:ht-cumulants) and (eq:chi4-moments), general form.** Let `K ≥ 0` be a coupling at which
`ξ₀ = (1 - y)/4`, `y = e^{-4K}`, lies inside the disk of convergence of `𝓑(·, y)`:
`|B_n(y)| r^n ≤ C` for `n ≥ 1` with some `r > ξ₀`. Then the pressure is real-analytic in the field
at `h = 0`, `𝓑(·, y)` is differentiable at `ξ₀`, the series converge absolutely, and
`χ_2 = 1 + 2 Σ_n ξ₀^n B_n(y) = 1 + 2 𝓑(ξ₀, y)`,
`χ_4 = -2 - 4 Σ_n (3n + 1) ξ₀^n B_n(y) = -2 χ_2 - 12 ξ₀ ∂_ξ 𝓑(ξ₀, y)`
(`𝓑(ξ, y)` is the library's `exAG_AisoB y ξ`). -/
theorem p2M_chi_of_radius (K : ℝ) (hK : 0 ≤ K) (r C : ℝ) (hr : exAE_d K < r)
    (hC : ∀ n : ℕ, |aeval (exAE_y K) (exAE_B (n + 1))| * r ^ (n + 1) ≤ C) :
    (AnalyticAt ℝ (fun h : ℝ ↦ pressure (fun _ ↦ K) h) 0 ∧
      DifferentiableAt ℝ (exAG_AisoB (exAE_y K)) (exAE_d K) ∧
      (Summable fun n : ℕ ↦ |exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))|) ∧
      Summable fun n : ℕ ↦ |(3 * ((n : ℝ) + 1) + 1) *
        (exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))|) ∧
    (p2M_chi 2 K = 1 + 2 * ∑' n : ℕ, exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) ∧
      p2M_chi 2 K = 1 + 2 * exAG_AisoB (exAE_y K) (exAE_d K)) ∧
    p2M_chi 4 K = -2 - 4 * ∑' n : ℕ, (3 * ((n : ℝ) + 1) + 1) *
        (exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) ∧
      p2M_chi 4 K = -2 * p2M_chi 2 K -
        12 * exAE_d K * deriv (exAG_AisoB (exAE_y K)) (exAE_d K) := by
  have hy1 : exAE_y K ≤ 1 := by
    rw [exAE_y, Real.exp_le_one_iff]
    linarith
  have hd0 : 0 ≤ exAE_d K := by
    rw [exAE_d]
    linarith
  have hξ : ‖exAE_d K‖ < r := by rwa [Real.norm_of_nonneg hd0]
  have htan : ∀ h : ℝ, HasDerivAt Real.tanh (1 - Real.tanh h ^ 2) h := fun h ↦
    (p2E_hasDerivAt_tanh h).congr_deriv (p2M_sech_sq h)
  have hΛ : ∀ h : ℝ, HasDerivAt (fun h : ℝ ↦ 3 * K + Real.log (2 * Real.cosh h))
      (Real.tanh h) h := by
    intro h
    have hc := Real.cosh_pos h
    refine ((((Real.hasDerivAt_cosh h).const_mul 2).log (by positivity)).const_add
      (3 * K)).congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hua : AnalyticAt ℝ Real.tanh 0 := by
    have h1 : Real.tanh = fun h : ℝ ↦ Real.sinh h / Real.cosh h :=
      funext fun h ↦ Real.tanh_eq_sinh_div_cosh h
    rw [h1]
    exact Real.analyticAt_sinh.fun_div Real.analyticAt_cosh (Real.cosh_pos 0).ne'
  have hΛa : AnalyticAt ℝ (fun h : ℝ ↦ 3 * K + Real.log (2 * Real.cosh h)) 0 := by
    refine analyticAt_const.fun_add ?_
    refine p2M_analyticAt_comp Real.log _ (2 * Real.cosh 0) 0 ?_ ?_ rfl
    · exact analyticAt_log (mul_pos two_pos (Real.cosh_pos 0))
    · exact analyticAt_const.fun_mul Real.analyticAt_cosh
  have hΦ : ∀ h : ℝ, pressure (fun _ ↦ K) h = (3 * K + Real.log (2 * Real.cosh h)) -
      ∑' n : ℕ, aeval (exAE_y K) (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        (exAE_d K * (1 - Real.tanh h ^ 2)) ^ (n + 1) := by
    intro h
    have h1 := ((exAP_main_J56 K hK).2.2.2.1 h).tsum_eq
    rw [← p2M_sech_sq, mul_one_div, h1]
    ring
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := p2M_cumulants
    (fun n ↦ aeval (exAE_y K) (exAE_B (n + 1))) r C hC (exAE_d K) hξ Real.tanh
    (fun h : ℝ ↦ 3 * K + Real.log (2 * Real.cosh h)) (fun h : ℝ ↦ pressure (fun _ ↦ K) h)
    Real.tanh_zero hua hΛa (Eventually.of_forall htan) (Eventually.of_forall hΛ)
    (Eventually.of_forall hΦ)
  exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h5⟩, h6, h7⟩

/-- **Audit C.08 (eq:ht-cumulants) and C.09 (eq:chi4-moments)** (appendix C, l.36-42), at high
temperature: for `K ≥ 0` with `1686 ξ₀ < 1`, `ξ₀ = (1 - y)/4`, `y = e^{-4K}` (a neighbourhood of
`K = 0`), the susceptibilities `χ_j = ∂_h^j ψ_{3D}(y, h)|_{h=0}` are
`χ_2 = 1 + 2 Σ_{n ≥ 1} ξ₀^n B_n(y) = 1 + 2 𝓑(ξ₀, y)` and
`χ_4 = -2 - 4 Σ_{n ≥ 1} (3n + 1) ξ₀^n B_n(y) = -2 χ_2 - 12 ξ₀ ∂_ξ 𝓑(ξ₀, y)`;
the pressure is real-analytic in `h` at `0` and the series converge absolutely. -/
theorem p2M_ht_cumulants (K : ℝ) (hK : 0 ≤ K) (hξ : 1686 * exAE_d K < 1) :
    (AnalyticAt ℝ (fun h : ℝ ↦ pressure (fun _ ↦ K) h) 0 ∧
      DifferentiableAt ℝ (exAG_AisoB (exAE_y K)) (exAE_d K) ∧
      (Summable fun n : ℕ ↦ |exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))|) ∧
      Summable fun n : ℕ ↦ |(3 * ((n : ℝ) + 1) + 1) *
        (exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))|) ∧
    (p2M_chi 2 K = 1 + 2 * ∑' n : ℕ, exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) ∧
      p2M_chi 2 K = 1 + 2 * exAG_AisoB (exAE_y K) (exAE_d K)) ∧
    p2M_chi 4 K = -2 - 4 * ∑' n : ℕ, (3 * ((n : ℝ) + 1) + 1) *
        (exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) ∧
      p2M_chi 4 K = -2 * p2M_chi 2 K -
        12 * exAE_d K * deriv (exAG_AisoB (exAE_y K)) (exAE_d K) := by
  refine p2M_chi_of_radius K hK (1 / 1686) 1 (by linarith) fun n ↦ ?_
  have hy0 : 0 < exAE_y K := Real.exp_pos _
  have hy1 : exAE_y K ≤ 1 := by
    rw [exAE_y, Real.exp_le_one_iff]
    linarith
  have h1 := p2M_B_norm_le (exAE_y K : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]
    linarith) (n + 1) (by omega)
  have h2 : aeval (exAE_y K : ℂ) (exAE_B (n + 1)) =
      ((aeval (exAE_y K) (exAE_B (n + 1)) : ℝ) : ℂ) :=
    Polynomial.aeval_algebraMap_apply ℂ (exAE_y K) (exAE_B (n + 1))
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  rw [one_div, inv_pow]
  exact mul_inv_le_one_of_le₀ h1 (by positivity)

/-! ### Complex couplings -/

noncomputable section

/-- `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` (eq:Bndef) at complex `(ξ, y)`. -/
def p2M_calB (y ξ : ℂ) : ℂ := ∑' n : ℕ, ξ ^ (n + 1) * aeval y (exAE_B (n + 1))

/-- The right side of (eq:field) at complex `(K, h)`, `y = e^{-4K}` (so `-(3/4) log y = 3K`):
`ψ_{3D}(y, h) = log(2 cosh h) + 3K - Σ_{n ≥ 1} (B_n(y)/n) ((1 - y)/(4 cosh² h))^n`. -/
def p2M_PsiC (K h : ℂ) : ℂ :=
  Complex.log (2 * Complex.cosh h) + 3 * K - ∑' n : ℕ,
    aeval (Complex.exp (-4 * K)) (exAE_B (n + 1)) / ((n : ℂ) + 1) *
      ((1 - Complex.exp (-4 * K)) / (4 * Complex.cosh h ^ 2)) ^ (n + 1)

end

/-- At real `K ≥ 0` and real `h` the function `p2M_PsiC` is the pressure `ψ_{3D}`. -/
theorem p2M_PsiC_real (K h : ℝ) (hK : 0 ≤ K) :
    p2M_PsiC (K : ℂ) (h : ℂ) = ((pressure (fun _ ↦ K) h : ℝ) : ℂ) := by
  have h1 := ((exAP_main_J56 K hK).2.2.2.1 h).tsum_eq
  have h2 : pressure (fun _ ↦ K) h = Real.log (2 * Real.cosh h) + 3 * K -
      ∑' n : ℕ, aeval (exAE_y K) (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1) := by
    rw [h1]
    ring
  have hy : Complex.exp (-4 * (K : ℂ)) = ((exAE_y K : ℝ) : ℂ) := by
    rw [exAE_y]
    push_cast
    rfl
  have hB : ∀ n : ℕ, aeval ((exAE_y K : ℝ) : ℂ) (exAE_B n) =
      ((aeval (exAE_y K) (exAE_B n) : ℝ) : ℂ) := fun n ↦
    Polynomial.aeval_algebraMap_apply ℂ (exAE_y K) (exAE_B n)
  have hl : Complex.log (2 * Complex.cosh (h : ℂ)) = ((Real.log (2 * Real.cosh h) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (mul_pos two_pos (Real.cosh_pos h)).le]
    push_cast
    rfl
  rw [h2, p2M_PsiC, hy, hl, Complex.ofReal_sub, Complex.ofReal_tsum]
  have hsum : ∑' n : ℕ, aeval ((exAE_y K : ℝ) : ℂ) (exAE_B (n + 1)) / ((n : ℂ) + 1) *
      ((1 - ((exAE_y K : ℝ) : ℂ)) / (4 * Complex.cosh (h : ℂ) ^ 2)) ^ (n + 1) =
      ∑' n : ℕ, ((aeval (exAE_y K) (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1) : ℝ) : ℂ) := by
    refine tsum_congr fun n ↦ ?_
    rw [hB, exAE_d]
    push_cast
    rw [div_div]
  rw [hsum]
  push_cast
  rfl

/-- **(eq:ht-cumulants) and (eq:chi4-moments) at complex couplings, general form.** Let
`y = e^{-4K}`, `ξ₀ = (1 - y)/4` with `‖ξ₀‖ < r` and `‖B_n(y)‖ r^n ≤ C` for `n ≥ 1`. Then the
function (eq:field) is analytic in `h` at `h = 0` and its second and fourth derivatives there are
the displayed sums. (With the paper's bound `|B_n(y)| ≤ 227^n` for `|y| ≤ 3/2` one takes
`r = 1/227`, `C = 1`.) -/
theorem p2M_chi_complex_of_radius (K y ξ₀ : ℂ) (hy : y = Complex.exp (-4 * K))
    (hξ₀ : ξ₀ = (1 - y) / 4) (r C : ℝ) (hr : ‖ξ₀‖ < r)
    (hC : ∀ n : ℕ, ‖aeval y (exAE_B (n + 1))‖ * r ^ (n + 1) ≤ C) :
    (AnalyticAt ℂ (p2M_PsiC K) 0 ∧ DifferentiableAt ℂ (p2M_calB y) ξ₀ ∧
      (Summable fun n : ℕ ↦ ‖ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1))‖) ∧
      Summable fun n : ℕ ↦ ‖(3 * ((n : ℂ) + 1) + 1) *
        (ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1)))‖) ∧
    (iteratedDeriv 2 (p2M_PsiC K) 0 =
        1 + 2 * ∑' n : ℕ, ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1)) ∧
      iteratedDeriv 2 (p2M_PsiC K) 0 = 1 + 2 * p2M_calB y ξ₀) ∧
    iteratedDeriv 4 (p2M_PsiC K) 0 = -2 - 4 * ∑' n : ℕ, (3 * ((n : ℂ) + 1) + 1) *
        (ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1))) ∧
      iteratedDeriv 4 (p2M_PsiC K) 0 = -2 * iteratedDeriv 2 (p2M_PsiC K) 0 -
        12 * ξ₀ * deriv (p2M_calB y) ξ₀ := by
  have hcne : ∀ᶠ h in 𝓝 (0 : ℂ), 2 * Complex.cosh h ∈ Complex.slitPlane := by
    have h1 : Continuous fun h : ℂ ↦ 2 * Complex.cosh h := by fun_prop
    refine h1.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [Complex.cosh_zero, mul_one]
    exact Or.inl (by norm_num)
  have hcne0 : ∀ h : ℂ, 2 * Complex.cosh h ∈ Complex.slitPlane → Complex.cosh h ≠ 0 := by
    intro h hh h0
    rw [h0, mul_zero] at hh
    exact Complex.zero_notMem_slitPlane hh
  have hsech : ∀ h : ℂ, Complex.cosh h ≠ 0 →
      1 / Complex.cosh h ^ 2 = 1 - Complex.tanh h ^ 2 := by
    intro h hc
    have h1 := Complex.cosh_sq h
    rw [Complex.tanh_eq_sinh_div_cosh, div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq
      (pow_ne_zero 2 hc), h1]
    ring
  have htfun : Complex.tanh = fun h : ℂ ↦ Complex.sinh h / Complex.cosh h :=
    funext fun h ↦ Complex.tanh_eq_sinh_div_cosh h
  have htan : ∀ᶠ h in 𝓝 (0 : ℂ), HasDerivAt Complex.tanh (1 - Complex.tanh h ^ 2) h := by
    filter_upwards [hcne] with h hh
    have hc := hcne0 h hh
    have h1 := (Complex.hasDerivAt_sinh h).fun_div (Complex.hasDerivAt_cosh h) hc
    rw [← htfun] at h1
    refine h1.congr_deriv ?_
    rw [← hsech h hc]
    have h2 := Complex.cosh_sq h
    congr 1
    linear_combination h2
  have hΛ : ∀ᶠ h in 𝓝 (0 : ℂ), HasDerivAt
      (fun h : ℂ ↦ Complex.log (2 * Complex.cosh h) + 3 * K) (Complex.tanh h) h := by
    filter_upwards [hcne] with h hh
    have hc := hcne0 h hh
    refine ((((Complex.hasDerivAt_cosh h).const_mul 2).clog hh).add_const (3 * K)).congr_deriv ?_
    rw [Complex.tanh_eq_sinh_div_cosh]
    field_simp
  have hua : AnalyticAt ℂ Complex.tanh 0 := by
    rw [htfun]
    exact Complex.analyticAt_sinh.fun_div Complex.analyticAt_cosh (by simp)
  have hΛa : AnalyticAt ℂ (fun h : ℂ ↦ Complex.log (2 * Complex.cosh h) + 3 * K) 0 := by
    refine AnalyticAt.fun_add ?_ analyticAt_const
    exact (analyticAt_const.fun_mul Complex.analyticAt_cosh).clog hcne.self_of_nhds
  have hΦ : ∀ᶠ h in 𝓝 (0 : ℂ), p2M_PsiC K h = (Complex.log (2 * Complex.cosh h) + 3 * K) -
      ∑' n : ℕ, aeval y (exAE_B (n + 1)) / ((n : ℂ) + 1) *
        (ξ₀ * (1 - Complex.tanh h ^ 2)) ^ (n + 1) := by
    filter_upwards [hcne] with h hh
    have h1 : (1 - Complex.exp (-4 * K)) / (4 * Complex.cosh h ^ 2) =
        ξ₀ * (1 - Complex.tanh h ^ 2) := by
      rw [← hsech h (hcne0 h hh), hξ₀, hy, mul_one_div, div_div]
    rw [p2M_PsiC, h1, ← hy]
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ, b = fun n ↦ aeval y (exAE_B (n + 1)) := ⟨_, rfl⟩
  have hbn : ∀ n, aeval y (exAE_B (n + 1)) = b n := fun n ↦ by rw [hb]
  simp only [hbn] at hC hΦ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := p2M_cumulants b r C hC ξ₀ hr Complex.tanh
    (fun h : ℂ ↦ Complex.log (2 * Complex.cosh h) + 3 * K) (p2M_PsiC K)
    Complex.tanh_zero hua hΛa htan hΛ hΦ
  have hcalB : p2M_calB y = fun ξ ↦ ∑' n : ℕ, ξ ^ (n + 1) * aeval y (exAE_B (n + 1)) := rfl
  have h8 : p2M_calB y ξ₀ = ∑' n : ℕ, ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1)) := rfl
  rw [h8, hcalB]
  simp only [hbn]
  exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h5⟩, h6, h7⟩

/-- **Audit C.08 and C.09 in the complex neighbourhood of `K = h = 0`** (appendix C, l.11-13 and
l.36-42). The conditions `|y| ≤ 3/2` and `1686 |ξ₀| < 1`, `y = e^{-4K}`, `ξ₀ = (1 - y)/4`, hold for
all complex `K` near `0`. Under them the function (eq:field) is analytic in `h` at `h = 0` and its
derivatives `χ_j = ∂_h^j ψ_{3D}(y, h)|_{h=0}` are
`χ_2 = 1 + 2 Σ ξ₀^n B_n(y) = 1 + 2 𝓑(ξ₀, y)`,
`χ_4 = -2 - 4 Σ (3n + 1) ξ₀^n B_n(y) = -2 χ_2 - 12 ξ₀ ∂_ξ 𝓑(ξ₀, y)`. -/
theorem p2M_ht_cumulants_complex :
    (∀ᶠ K in 𝓝 (0 : ℂ), ‖Complex.exp (-4 * K)‖ ≤ 3 / 2 ∧
      1686 * ‖(1 - Complex.exp (-4 * K)) / 4‖ < 1) ∧
    ∀ K y ξ₀ : ℂ, y = Complex.exp (-4 * K) → ξ₀ = (1 - y) / 4 → ‖y‖ ≤ 3 / 2 →
      1686 * ‖ξ₀‖ < 1 →
      (AnalyticAt ℂ (p2M_PsiC K) 0 ∧ DifferentiableAt ℂ (p2M_calB y) ξ₀ ∧
        (Summable fun n : ℕ ↦ ‖ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1))‖) ∧
        Summable fun n : ℕ ↦ ‖(3 * ((n : ℂ) + 1) + 1) *
          (ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1)))‖) ∧
      (iteratedDeriv 2 (p2M_PsiC K) 0 =
          1 + 2 * ∑' n : ℕ, ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1)) ∧
        iteratedDeriv 2 (p2M_PsiC K) 0 = 1 + 2 * p2M_calB y ξ₀) ∧
      iteratedDeriv 4 (p2M_PsiC K) 0 = -2 - 4 * ∑' n : ℕ, (3 * ((n : ℂ) + 1) + 1) *
          (ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1))) ∧
        iteratedDeriv 4 (p2M_PsiC K) 0 = -2 * iteratedDeriv 2 (p2M_PsiC K) 0 -
          12 * ξ₀ * deriv (p2M_calB y) ξ₀ := by
  constructor
  · have h1 : Tendsto (fun K : ℂ ↦ ‖Complex.exp (-4 * K)‖) (𝓝 0) (𝓝 1) := by
      have h : Continuous fun K : ℂ ↦ ‖Complex.exp (-4 * K)‖ := by fun_prop
      simpa using h.tendsto 0
    have h2 : Tendsto (fun K : ℂ ↦ 1686 * ‖(1 - Complex.exp (-4 * K)) / 4‖) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun K : ℂ ↦ 1686 * ‖(1 - Complex.exp (-4 * K)) / 4‖ := by fun_prop
      simpa using h.tendsto 0
    filter_upwards [h1.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)),
      h2.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with K h3 h4
    exact ⟨h3, h4⟩
  intro K y ξ₀ hy hξ₀ hy2 hξ
  refine p2M_chi_complex_of_radius K y ξ₀ hy hξ₀ (1 / 1686) 1 (by linarith) fun n ↦ ?_
  rw [one_div, inv_pow]
  exact mul_inv_le_one_of_le₀ (p2M_B_norm_le y hy2 (n + 1) (by omega)) (by positivity)

end Ising3D
