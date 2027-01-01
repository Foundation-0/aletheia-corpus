import Ising.PaperII.Cubic.ProductFormula.Product
import Ising.PaperII.Cubic.ProductFormula.Real

/-!
# Stage AE: exact finite-size cancellation and the product formula (entry points)

One entry point per inventory entry of stage AE of `manuscript/cubic_ising_ams.tex`
(Section 5, tex 856-1081):

* I28 `cubAE_I28_placement` — Lemma 5.1 (`bulk:placement`, tex 856-897);
* I29 `cubAE_I29_fhat` — the definition of `f̂_L` (eq. `bulk:fhat-definition`, tex 899-909);
* I30 `cubAE_I30_accelerated` — Theorem 5.2 (`bulk:accelerated`, tex 911-997);
* I31 `cubAE_I31_definitions` — `P^λ`, `B₀`, `T_m`, `𝒢₃`, `𝒢₃^r` (tex 999-1023);
* I32 `cubAE_I32_product` — Theorem 5.3 (`bulk:product`, tex 1025-1081).

Formal series live in `ℚ[[t₁, t₂, t₃]] = MvPowerSeries (Fin 3) ℚ`; `O_tot(t^m)` is stage AB's
`cubAB_IsOTot`; real statements are on `[0, 1]³ = Set.Icc 0 1`; `φ₃ = cubAD_phi3` and
`A(t) = cubAD_A t` are stage AD's.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Filter Topology MvPowerSeries.WithPiTopology

/-- **I28, Lemma 5.1** (`bulk:placement`, tex 856-869). For `α ∈ ℕ³` with `N = |α| > 0` there
are rationals `a, b, c, d`, independent of `L`, with
`[t^α] L^{-3} log P^□_L = a + b/L + c/L² + d/L³` for every integer `L ≥ N/2`, and
`a = [t^α] Φ₃`. Every coefficient with an odd directional exponent vanishes (for every `L`, and
in `Φ₃`). -/
theorem cubAE_I28_placement :
    (∀ α : Fin 3 →₀ ℕ, 0 < α.degree →
      ∃ a b c d : ℚ, a = MvPowerSeries.coeff α cubAB_Phi3 ∧
        ∀ L : ℕ, (α.degree : ℚ) / 2 ≤ L →
          MvPowerSeries.coeff α (((L : ℚ) ^ 3)⁻¹ • cubAE_logP L) =
            a + b / L + c / (L : ℚ) ^ 2 + d / (L : ℚ) ^ 3) ∧
    (∀ (L : ℕ) (α : Fin 3 →₀ ℕ) (i : Fin 3), Odd (α i) →
      MvPowerSeries.coeff α (((L : ℚ) ^ 3)⁻¹ • cubAE_logP L) = 0 ∧
        MvPowerSeries.coeff α cubAB_Phi3 = 0) := by
  refine ⟨cubAE_placement, fun L α i hi ↦ ⟨?_, cubAB_coeff_Phi_eq_zero_of_odd α hi⟩⟩
  rw [MvPowerSeries.coeff_smul, cubAE_coeff_logP_eq_zero_of_odd L α hi, mul_zero]

/-- **I29, definition of `f̂_L`** (eq. `bulk:fhat-definition`, tex 899-909, and tex 928-934).
`cubAE_fhat L = (-8 log P^□_L + 14 log P^□_{2L} - 7 log P^□_{4L} + log P^□_{8L}) / (168 L³)` in
`ℚ[[t]]` (with constant term `0`), `cubAE_fhatR L t` the same expression with real logarithms;
both equal `-f_L/21 + 14 f_{2L}/21 - 56 f_{4L}/21 + 64 f_{8L}/21` with `f_L = L^{-3} log P^□_L`
(formal, resp. stage AD's real `cubAD_f`), for `L ≥ 1`. -/
theorem cubAE_I29_fhat :
    (∀ L : ℕ, cubAE_fhat L = (168 * (L : ℚ) ^ 3)⁻¹ • ((-8 : ℚ) • cubAE_logP L +
      (14 : ℚ) • cubAE_logP (2 * L) - (7 : ℚ) • cubAE_logP (4 * L) + cubAE_logP (8 * L))) ∧
    (∀ (L : ℕ) (t : Fin 3 → ℝ), cubAE_fhatR L t =
      (-8 * Real.log (MvPolynomial.aeval t (cubAD_P L)) +
        14 * Real.log (MvPolynomial.aeval t (cubAD_P (2 * L))) -
        7 * Real.log (MvPolynomial.aeval t (cubAD_P (4 * L))) +
        Real.log (MvPolynomial.aeval t (cubAD_P (8 * L)))) / (168 * (L : ℝ) ^ 3)) ∧
    (∀ L : ℕ, MvPowerSeries.constantCoeff (cubAE_fhat L) = 0) ∧
    (∀ L : ℕ, 1 ≤ L → cubAE_fhat L =
      (-(1 / 21) : ℚ) • (((L : ℚ) ^ 3)⁻¹ • cubAE_logP L) +
      (14 / 21 : ℚ) • ((((2 * L : ℕ) : ℚ) ^ 3)⁻¹ • cubAE_logP (2 * L)) -
      (56 / 21 : ℚ) • ((((4 * L : ℕ) : ℚ) ^ 3)⁻¹ • cubAE_logP (4 * L)) +
      (64 / 21 : ℚ) • ((((8 * L : ℕ) : ℚ) ^ 3)⁻¹ • cubAE_logP (8 * L))) ∧
    (∀ (L : ℕ) (t : Fin 3 → ℝ), 1 ≤ L → cubAE_fhatR L t =
      -(1 / 21) * cubAD_f L t + 14 / 21 * cubAD_f (2 * L) t -
        56 / 21 * cubAD_f (4 * L) t + 64 / 21 * cubAD_f (8 * L) t) := by
  refine ⟨fun L ↦ rfl, fun L t ↦ ?_, cubAE_constantCoeff_fhat,
    fun L hL ↦ cubAE_fhat_eq_comb (by omega), fun L t hL ↦ cubAE_fhatR_eq (by omega) t⟩
  simp only [cubAE_fhatR, cubAE_Pval]

/-- **I30, Theorem 5.2** (`bulk:accelerated`, tex 911-924). For every `L ≥ 1`,
`f̂_L - Φ₃ = O_tot(t^{2L+2})` (eq. `bulk:formal-accuracy`), and for every `t ∈ [0, 1]³`,
`|φ₃(t) - f̂_L(t)| ≤ 47 A(t) / (168 L)` (eq. `bulk:accelerated-error`). -/
theorem cubAE_I30_accelerated :
    (∀ L : ℕ, 1 ≤ L → cubAB_IsOTot (cubAE_fhat L - cubAB_Phi3) (2 * L + 2)) ∧
    (∀ L : ℕ, 1 ≤ L → ∀ t ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
      |cubAD_phi3 t - cubAE_fhatR L t| ≤ 47 * cubAD_A t / (168 * L)) :=
  ⟨cubAE_fhat_sub_Phi3, fun L hL _ ht ↦ cubAE_abs_phi3_sub_fhatR L hL ht⟩

set_option maxRecDepth 4000 in
/-- **I31, the definitions of tex 999-1023.** The formal power `P^λ = exp (λ log P)`
(`cubAE_fpow`) of a series with constant term `1` has constant term `1`, agrees with the ordinary
power for natural exponents and satisfies `P^{λ+μ} = P^λ P^μ`; `B₀ = exp f̂_1` and
`T_m = exp (f̂_{2L} - f̂_L)`, `L = 2^m` (formal and real); on `[0, 1]³` the bases of the real
powers `B₀(t)`, `T_m(t)` are positive; `𝒢₃^r = exp φ₃`; and the isotropic series `G₃` of stage AB
is `𝒢₃(z, z, z)`. (The recursion depth is raised because checking the restated real bases
against the lemmas unfolds the powers `x ^ 120` of `ℝ`.) -/
theorem cubAE_I31_definitions :
    (∀ (P : MvPowerSeries (Fin 3) ℚ), MvPowerSeries.constantCoeff P = 1 →
      (∀ r : ℚ, MvPowerSeries.constantCoeff (cubAE_fpow P r) = 1) ∧
      (∀ n : ℕ, cubAE_fpow P n = P ^ n) ∧
      (∀ r s : ℚ, cubAE_fpow P (r + s) = cubAE_fpow P r * cubAE_fpow P s)) ∧
    cubAE_B0 = cubAE_exp (cubAE_fhat 1) ∧
    (∀ m : ℕ, cubAE_T m = cubAE_exp (cubAE_fhat (2 ^ (m + 1)) - cubAE_fhat (2 ^ m))) ∧
    cubAE_G3 = cubAE_exp cubAB_Phi3 ∧
    (∀ t ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
      0 < cubAE_Pval 8 t * cubAE_Pval 2 t ^ 14 / (cubAE_Pval 4 t ^ 7 * cubAE_Pval 1 t ^ 8) ∧
      (∀ m : ℕ, 0 < cubAE_Pval (2 ^ m) t ^ 64 * cubAE_Pval (4 * 2 ^ m) t ^ 70 *
        cubAE_Pval (16 * 2 ^ m) t /
          (cubAE_Pval (2 * 2 ^ m) t ^ 120 * cubAE_Pval (8 * 2 ^ m) t ^ 15)) ∧
      cubAE_B0R t = Real.exp (cubAE_fhatR 1 t) ∧
      (∀ m : ℕ, cubAE_TR m t = Real.exp (cubAE_fhatR (2 ^ (m + 1)) t - cubAE_fhatR (2 ^ m) t)) ∧
      cubAE_G3R t = Real.exp (cubAD_phi3 t)) ∧
    MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) cubAE_G3 = cubAB_G3 := by
  refine ⟨fun P hP ↦ ⟨cubAE_constantCoeff_fpow hP, cubAE_fpow_natCast hP, cubAE_fpow_add hP⟩,
    cubAE_B0_eq, cubAE_T_eq, rfl, fun t ht ↦ ⟨cubAE_B0R_base_pos ht,
      fun m ↦ cubAE_TR_base_pos m ht, cubAE_B0R_eq ht, fun m ↦ cubAE_TR_eq m ht, rfl⟩,
    cubAE_G3_rename⟩

/-- **I32, Theorem 5.3** (`bulk:product`, tex 1025-1046).
* Formal (in `ℚ[[t₁, t₂, t₃]]`): `T_m - 1 = O_tot(t^{2^{m+1}+2})` (eq. `bulk:factor-order`); the
  product `B₀ ∏_{m ≥ 0} T_m` is well defined: `(T_m)` is multipliable in the coefficientwise
  topology and `𝒢₃ = B₀ ∏'_{m ≥ 0} T_m` (eq. `bulk:formal-product`); coefficientwise,
  `[t^α] 𝒢_{3,M} = [t^α] 𝒢₃` as soon as `|α| < 2^{M+1} + 2`; and `𝒢_{3,M} = exp f̂_{2^M}`.
* Real (on `[0, 1]³`): `𝒢_{3,M}(t) = exp f̂_{2^M}(t)`,
  `|log 𝒢₃^r(t) - log 𝒢_{3,M}(t)| ≤ 47 A(t) / (168 · 2^M)` (eq. `bulk:product-error`), and the
  real products converge to `𝒢₃^r` uniformly on `[0, 1]³`. -/
theorem cubAE_I32_product :
    (∀ m : ℕ, cubAB_IsOTot (cubAE_T m - 1) (2 ^ (m + 1) + 2)) ∧
    (Multipliable cubAE_T ∧ cubAE_G3 = cubAE_B0 * ∏' m, cubAE_T m) ∧
    (∀ (M : ℕ) (α : Fin 3 →₀ ℕ), α.degree < 2 ^ (M + 1) + 2 →
      MvPowerSeries.coeff α (cubAE_G3M M) = MvPowerSeries.coeff α cubAE_G3) ∧
    (∀ M : ℕ, cubAE_G3M M = cubAE_exp (cubAE_fhat (2 ^ M))) ∧
    (∀ M : ℕ, ∀ t ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
      cubAE_G3MR M t = Real.exp (cubAE_fhatR (2 ^ M) t) ∧
      |Real.log (cubAE_G3R t) - Real.log (cubAE_G3MR M t)| ≤
        47 * cubAD_A t / (168 * (2 : ℝ) ^ M)) ∧
    TendstoUniformlyOn cubAE_G3MR cubAE_G3R atTop (Set.Icc (0 : Fin 3 → ℝ) 1) :=
  ⟨cubAE_T_sub_one, cubAE_hasProd, fun _ _ hα ↦ cubAE_coeff_G3M hα, cubAE_G3M_eq,
    fun M _ ht ↦ ⟨cubAE_G3MR_eq M ht, cubAE_abs_log_G3R_sub M ht⟩,
    cubAE_tendstoUniformlyOn_G3MR⟩

end

end Ising3D
