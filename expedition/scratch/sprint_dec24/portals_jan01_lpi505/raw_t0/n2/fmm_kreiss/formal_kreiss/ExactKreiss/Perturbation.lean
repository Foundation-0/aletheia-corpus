import ExactKreiss.Base
import ExactKreiss.Circle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Section 2: Balanced Perturbation Inequality (Lemma 1) and Möbius Circle Balancing (Lemma 2)

Proves:
1. `balanced_perturbation_ineq` (Lemma 1):
   for complex linear `V : (ι → ℂ) →ₗ[ℂ] H`, `1 < p < 2`, `γ = 2 / p - 1`, extremizer `c` with
   `∑ ‖c j‖^p = 1`, `‖V c‖ = M`, and unimodular `lam` with `∑ ‖c j‖^p • lam j = 0`,
   `‖V (c * lam)‖^2 + γ^2 * ‖V (c * conj lam)‖^2 ≤ (1 - γ) * M^2`.
2. `mobius_circle_balancing` (Lemma 2):
   for `s`-separated angles in an arc of angular diameter `ℓ < 1 / 4` and probability weights
   `μ j ≤ 1 / 4`, there exist `ζ : Real.Angle` and `t ∈ [s / (4 π), 3 ℓ]` with
   `∑ j, μ j * q_t (unitVec (θ j - ζ)) = 0`.
-/

noncomputable section

namespace ExactKreiss

open Real Complex Filter Topology Finset
open scoped InnerProductSpace

section Lemma1

/-- Second-order symmetric difference limit via Cauchy's MVT:
if `f 0 = 1`, `f' 0 = 0`, `HasDerivAt f (f' u) u` on `(-δ, δ)`, and `HasDerivAt f' d₂ 0`, then
`(f u + f (-u) - 2) / (2 * u^2) → d₂ / 2` as `u → 0⁺`. -/
private theorem tendsto_symm_second_diff {f f' : ℝ → ℝ} {δ d₂ : ℝ} (hδ : 0 < δ)
    (hf0 : f 0 = 1) (hf'0 : f' 0 = 0)
    (hderiv : ∀ u ∈ Set.Ioo (-δ) δ, HasDerivAt f (f' u) u)
    (hderiv2 : HasDerivAt f' d₂ 0) :
    Tendsto (fun u : ℝ => (f u + f (-u) - 2) / (2 * u ^ 2)) (𝓝[>] 0) (𝓝 (d₂ / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- From `HasDerivAt f' d₂ 0`, `(f' t - 0) / t` is within `ε` of `d₂` for `0 < |t| < η`
  have hsl := hasDerivAt_iff_tendsto_slope.mp hderiv2
  rw [Metric.tendsto_nhdsWithin_nhds] at hsl
  obtain ⟨η, hη_pos, hη⟩ := hsl ε hε
  refine ⟨min (δ / 2) η, lt_min (by positivity) hη_pos, fun u hu_pos hu_dist => ?_⟩
  rw [Set.mem_Ioi] at hu_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hu_dist
  have hu_lt_δ : u < δ := lt_of_lt_of_le (lt_of_lt_of_le hu_dist (min_le_left _ _)) (by linarith)
  have hu_lt_η : u < η := lt_of_lt_of_le hu_dist (min_le_right _ _)
  let G : ℝ → ℝ := fun t => f t + f (-t) - 2
  let G' : ℝ → ℝ := fun t => f' t - f' (-t)
  let H : ℝ → ℝ := fun t => 2 * t ^ 2
  let H' : ℝ → ℝ := fun t => 4 * t
  have hG_deriv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt G (G' t) t := by
    intro t ht
    have ht1 : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht2 : -t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := hderiv t ht1
    have h2 : HasDerivAt (fun x => f (-x)) (f' (-t) * (-1)) t :=
      (hderiv (-t) ht2).comp t (hasDerivAt_neg t)
    have h3 := (h1.add h2).sub_const 2
    refine h3.congr_deriv ?_
    dsimp [G']; ring
  have hG_cont : ContinuousOn G (Set.Icc 0 u) := by
    intro t ht
    have ht1 : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht2 : -t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := (hderiv t ht1).continuousAt
    have h2 := ((hderiv (-t) ht2).comp t (hasDerivAt_neg t)).continuousAt
    exact ((h1.add h2).sub continuousAt_const).continuousWithinAt
  have hH_deriv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt H (H' t) t := by
    intro t _
    have := (hasDerivAt_pow 2 t).const_mul 2
    refine this.congr_deriv ?_
    dsimp [H']; ring
  have hH_cont : ContinuousOn H (Set.Icc 0 u) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn
  obtain ⟨ξ, hξ_mem, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope G G' hu_pos hG_cont hG_deriv
    H H' hH_cont hH_deriv
  have hG0 : G 0 = 0 := by dsimp [G]; rw [neg_zero, hf0]; ring
  have hH0 : H 0 = 0 := by dsimp [H]; ring
  have hξ_pos : 0 < ξ := hξ_mem.1
  have hξ_lt_η : ξ < η := hξ_mem.2.trans hu_lt_η
  have hratio_eq : G u / H u = ((ξ⁻¹ * (f' ξ - f' 0)) + ((-ξ)⁻¹ * (f' (-ξ) - f' 0))) / 4 := by
    have hHu_ne : H u ≠ 0 := by dsimp [H]; positivity
    have hH'ξ_ne : H' ξ ≠ 0 := by dsimp [H']; positivity
    rw [hG0, hH0, sub_zero, sub_zero] at hratio
    have hdiv : G u / H u = G' ξ / H' ξ := by
      rw [div_eq_div_iff hHu_ne hH'ξ_ne]; linarith
    rw [hdiv]
    dsimp [G', H']
    rw [hf'0]
    field_simp [hξ_pos.ne']
    ring
  have h1 : dist (ξ⁻¹ * (f' ξ - f' 0)) d₂ < ε := by
    have h := hη (show ξ ∈ ({0}ᶜ : Set ℝ) from hξ_pos.ne')
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hξ_pos]; exact hξ_lt_η)
    simpa [slope, vsub_eq_sub, smul_eq_mul] using h
  have h2 : dist ((-ξ)⁻¹ * (f' (-ξ) - f' 0)) d₂ < ε := by
    have h := hη (show -ξ ∈ ({0}ᶜ : Set ℝ) from neg_ne_zero.mpr hξ_pos.ne')
      (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hξ_pos]; exact hξ_lt_η)
    simpa [slope, vsub_eq_sub, smul_eq_mul] using h
  change dist (G u / H u) (d₂ / 2) < ε
  rw [hratio_eq, Real.dist_eq]
  rw [Real.dist_eq] at h1 h2
  have hrewrite :
      (ξ⁻¹ * (f' ξ - f' 0) + (-ξ)⁻¹ * (f' (-ξ) - f' 0)) / 4 - d₂ / 2 =
        ((ξ⁻¹ * (f' ξ - f' 0) - d₂) + ((-ξ)⁻¹ * (f' (-ξ) - f' 0) - d₂)) / 4 := by ring
  rw [hrewrite, abs_div, show |(4 : ℝ)| = 4 by norm_num]
  have habs := abs_add_le (ξ⁻¹ * (f' ξ - f' 0) - d₂) ((-ξ)⁻¹ * (f' (-ξ) - f' 0) - d₂)
  linarith

/-- Second-variation directional bound for a complex-linear operator `V : ℓ^p_ι → H`:
for any complex vector `h` with `∑ μ_j h_j = 0`,
`‖V (c * h)‖^2 ≤ M^2 * ∑ μ_j ((p - 1) (Re h_j)^2 + (Im h_j)^2)`. -/
private theorem directional_second_variation {ι : Type*} [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p M : ℝ} (hp1 : 1 < p) (hM : 0 ≤ M)
    (V : (ι → ℂ) →ₗ[ℂ] H)
    (hV : ∀ w : ι → ℂ, ‖V w‖ ≤ M * (∑ j : ι, ‖w j‖ ^ p) ^ (1 / p))
    {c : ι → ℂ} (hc_norm : ∑ j : ι, ‖c j‖ ^ p = 1) (hc_max : ‖V c‖ = M)
    {h : ι → ℂ} (hh_bal : ∑ j : ι, ((‖c j‖ ^ p : ℝ) : ℂ) * h j = 0) :
    ‖V (fun j => c j * h j)‖ ^ 2 ≤
      M ^ 2 * ∑ j : ι, ‖c j‖ ^ p * ((p - 1) * (h j).re ^ 2 + (h j).im ^ 2) := by
  have hp0 : 0 < p := by linarith
  let μ : ι → ℝ := fun j => ‖c j‖ ^ p
  let a : ι → ℝ := fun j => (h j).re
  let b : ι → ℝ := fun j => (h j).im
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j => Real.rpow_nonneg (norm_nonneg _) p
  have hμ_sum : ∑ j : ι, μ j = 1 := hc_norm
  have ha_bal : ∑ j : ι, μ j * a j = 0 := by
    have hre := congrArg Complex.re hh_bal
    simp only [Complex.re_sum, Complex.zero_re] at hre
    refine hre.symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [μ, a, Complex.mul_re]
  -- Choose `δ > 0` so `1 + u * a j > 1 / 2` for all `|u| < δ` and all `j`
  let A_max : ℝ := 1 + ∑ j : ι, |a j|
  have hA_pos : 0 < A_max := by
    have : 0 ≤ ∑ j : ι, |a j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [A_max]; linarith
  set δ : ℝ := 1 / (2 * A_max)
  have hδ_pos : 0 < δ := by positivity
  let q : ι → ℝ → ℝ := fun j u => (1 + u * a j) ^ 2 + (u * b j) ^ 2
  let q' : ι → ℝ → ℝ := fun j u => 2 * (1 + u * a j) * a j + 2 * (u * b j) * b j
  have hq_pos : ∀ j (u : ℝ), u ∈ Set.Ioo (-δ) δ → 0 < q j u := by
    intro j u hu
    have haj_le : |a j| ≤ A_max := by
      have h1 : |a j| ≤ ∑ k : ι, |a k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (a k)) (Finset.mem_univ j)
      dsimp [A_max]; linarith
    have hu_abs : |u| < δ := abs_lt.mpr hu
    have hprod : |u * a j| < 1 / 2 := by
      rw [abs_mul]
      calc
        |u| * |a j| ≤ |u| * A_max := mul_le_mul_of_nonneg_left haj_le (abs_nonneg u)
        _ < δ * A_max := mul_lt_mul_of_pos_right hu_abs hA_pos
        _ = 1 / 2 := by dsimp [δ]; field_simp [hA_pos.ne']
    have h1 : 1 / 2 < 1 + u * a j := by linarith [(abs_lt.mp hprod).1]
    dsimp [q]; positivity
  have hq_deriv : ∀ j u, HasDerivAt (q j) (q' j u) u := by
    intro j u
    have h1 : HasDerivAt (fun t : ℝ => 1 + t * a j) (a j) u := by
      simpa using ((hasDerivAt_id u).mul_const (a j)).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => t * b j) (b j) u := by
      simpa using (hasDerivAt_id u).mul_const (b j)
    have h3 := (h1.pow 2).add (h2.pow 2)
    refine h3.congr_deriv ?_
    dsimp [q']; ring
  have hq'_deriv : ∀ j, HasDerivAt (q' j) (2 * (a j ^ 2 + b j ^ 2)) 0 := by
    intro j
    have h1 : HasDerivAt (fun t : ℝ => 2 * (1 + t * a j) * a j) (2 * a j ^ 2) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (a j)).const_add 1).const_mul 2 |>.mul_const (a j)
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t : ℝ => 2 * (t * b j) * b j) (2 * b j ^ 2) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (b j)).const_mul 2 |>.mul_const (b j)
      refine this.congr_deriv ?_; ring
    have h3 := h1.add h2
    refine h3.congr_deriv ?_; ring
  let g : ι → ℝ → ℝ := fun j u => (q j u) ^ (p / 2)
  let g' : ι → ℝ → ℝ := fun j u => (p / 2) * (q j u) ^ (p / 2 - 1) * q' j u
  have hg_deriv : ∀ j u, u ∈ Set.Ioo (-δ) δ → HasDerivAt (g j) (g' j u) u := by
    intro j u hu
    have h1 := ((hq_deriv j u).rpow_const (p := p / 2) (Or.inl (hq_pos j u hu).ne'))
    refine h1.congr_deriv ?_
    dsimp [g']; ring
  have hg'_deriv0 : ∀ j, HasDerivAt (g' j) (p * ((p - 1) * a j ^ 2 + b j ^ 2)) 0 := by
    intro j
    have hq0 : q j 0 = 1 := by dsimp [q]; ring
    have hq'0 : q' j 0 = 2 * a j := by dsimp [q']; ring
    have hpow : HasDerivAt (fun t : ℝ => (q j t) ^ (p / 2 - 1))
        ((p / 2 - 1) * (1 : ℝ) ^ (p / 2 - 1 - 1) * (2 * a j)) 0 := by
      have hraw := (hq_deriv j 0).rpow_const (p := p / 2 - 1) (Or.inl (by rw [hq0]; norm_num))
      refine hraw.congr_deriv ?_
      rw [hq0, hq'0]; ring
    have hmul := (hpow.const_mul (p / 2)).mul (hq'_deriv j)
    refine hmul.congr_deriv ?_
    rw [hq0, hq'0, Real.one_rpow, Real.one_rpow]
    ring
  let ψ : ℝ → ℝ := fun u => ∑ j : ι, μ j * g j u
  let ψ' : ℝ → ℝ := fun u => ∑ j : ι, μ j * g' j u
  have hψ0 : ψ 0 = 1 := by
    dsimp [ψ, g, q]; simp [hμ_sum]
  have hψ'0 : ψ' 0 = 0 := by
    have hterm : ∀ j : ι, μ j * g' j 0 = p * (μ j * a j) := by
      intro j; dsimp [g', q, q']; simp; ring
    dsimp [ψ']; simp_rw [hterm, ← Finset.mul_sum, ha_bal, mul_zero]
  have hψ_pos : ∀ u ∈ Set.Ioo (-δ) δ, 0 < ψ u := by
    intro u hu
    have hne : (Finset.univ.filter (fun j : ι => 0 < μ j)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ j : ι, μ j = 0 := Finset.sum_eq_zero fun j _ => by
        have hle : ¬ (0 < μ j) := fun hpos => by
          have : j ∈ Finset.univ.filter (fun j : ι => 0 < μ j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
          rw [hempty] at this; exact Finset.notMem_empty j this
        exact le_antisymm (not_lt.mp hle) (hμ_nn j)
      linarith
    obtain ⟨j₀, hj₀⟩ := hne
    have hμ0 : 0 < μ j₀ := (Finset.mem_filter.mp hj₀).2
    have hterm_pos : 0 < μ j₀ * g j₀ u :=
      mul_pos hμ0 (Real.rpow_pos_of_pos (hq_pos j₀ u hu) _)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun j _ => mul_nonneg (hμ_nn j) (Real.rpow_nonneg (hq_pos j u hu).le _))
        (Finset.mem_univ j₀))
  have hψ_deriv : ∀ u ∈ Set.Ioo (-δ) δ, HasDerivAt ψ (ψ' u) u := by
    intro u hu
    exact HasDerivAt.fun_sum fun j _ => (hg_deriv j u hu).const_mul (μ j)
  set S₂ : ℝ := ∑ j : ι, μ j * ((p - 1) * a j ^ 2 + b j ^ 2)
  have hψ'_deriv0 : HasDerivAt ψ' (p * S₂) 0 := by
    have h1 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hg'_deriv0 j).const_mul (μ j)
    refine h1.congr_deriv ?_
    dsimp [S₂]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  let φ : ℝ → ℝ := fun u => (ψ u) ^ (2 / p)
  let φ' : ℝ → ℝ := fun u => (2 / p) * (ψ u) ^ (2 / p - 1) * ψ' u
  have hφ0 : φ 0 = 1 := by dsimp [φ]; rw [hψ0, Real.one_rpow]
  have hφ'0 : φ' 0 = 0 := by dsimp [φ']; rw [hψ'0, mul_zero]
  have hφ_deriv : ∀ u ∈ Set.Ioo (-δ) δ, HasDerivAt φ (φ' u) u := by
    intro u hu
    have := (hψ_deriv u hu).rpow_const (p := 2 / p) (Or.inl (hψ_pos u hu).ne')
    refine this.congr_deriv ?_
    dsimp [φ']; ring
  have hφ'_deriv0 : HasDerivAt φ' (2 * S₂) 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
    have hpow := (hψ_deriv 0 h0_mem).rpow_const (p := 2 / p - 1) (Or.inl (by rw [hψ0]; norm_num))
    have hmul := (hpow.const_mul (2 / p)).mul hψ'_deriv0
    refine hmul.congr_deriv ?_
    rw [hψ0, hψ'0, Real.one_rpow, Real.one_rpow]
    field_simp [hp0.ne']
    ring
  have hlim := tendsto_symm_second_diff hδ_pos hφ0 hφ'0 hφ_deriv hφ'_deriv0
  -- Compare `‖V (c * h)‖^2` with `M^2 * (φ u + φ (-u) - 2) / (2 u^2)` for all `u > 0`
  have hineq : ∀ u : ℝ, 0 < u →
      ‖V (fun j => c j * h j)‖ ^ 2 ≤ M ^ 2 * ((φ u + φ (-u) - 2) / (2 * u ^ 2)) := by
    intro u hu
    have hnorm_p : ∀ t : ℝ,
        (∑ j : ι, ‖c j * (1 + (t : ℂ) * h j)‖ ^ p) ^ (1 / p) = (ψ t) ^ (1 / p) := by
      intro t
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      congr 1
      have hsq : ‖(1 : ℂ) + (t : ℂ) * h j‖ ^ 2 = q j t := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [q, a, b, Complex.mul_re, Complex.mul_im]
        ring
      have hnn : 0 ≤ ‖(1 : ℂ) + (t : ℂ) * h j‖ := norm_nonneg _
      dsimp [g]
      rw [← hsq, ← Real.rpow_natCast ‖(1 : ℂ) + (t : ℂ) * h j‖ 2,
        ← Real.rpow_mul hnn]
      congr 1; push_cast; ring
    have hbound_t : ∀ t : ℝ, ‖V (fun j => c j * (1 + (t : ℂ) * h j))‖ ^ 2 ≤ M ^ 2 * φ t := by
      intro t
      have h1 := hV (fun j => c j * (1 + (t : ℂ) * h j))
      rw [hnorm_p t] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hψ_nn : 0 ≤ ψ t := Finset.sum_nonneg fun j _ =>
        mul_nonneg (hμ_nn j) (Real.rpow_nonneg (by dsimp [q]; positivity) _)
      have hrpow2 : ((ψ t) ^ (1 / p)) ^ 2 = φ t := by
        dsimp [φ]
        rw [← Real.rpow_natCast ((ψ t) ^ (1 / p)) 2, ← Real.rpow_mul hψ_nn]
        congr 1; push_cast; ring
      rw [mul_pow, hrpow2] at h2
      exact h2
    have hplus : V (fun j => c j * (1 + (u : ℂ) * h j)) =
        V c + (u : ℂ) • V (fun j => c j * h j) := by
      rw [← map_smul, ← map_add]
      congr 1; ext j; simp [mul_add]; ring
    have hminus : V (fun j => c j * (1 + ((-u : ℝ) : ℂ) * h j)) =
        V c - (u : ℂ) • V (fun j => c j * h j) := by
      rw [← map_smul, ← map_sub]
      congr 1; ext j; simp [mul_add]; ring
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (V c) ((u : ℂ) • V (fun j => c j * h j))
    rw [← hplus, ← hminus, hc_max, norm_smul, Complex.norm_of_nonneg hu.le, mul_pow] at hpar
    have hbp := hbound_t u
    have hbm := hbound_t (-u)
    have h2u2 : 0 < 2 * u ^ 2 := by positivity
    rw [mul_div_assoc', le_div_iff₀ h2u2]
    nlinarith
  have hlim_M : Tendsto (fun u : ℝ => M ^ 2 * ((φ u + φ (-u) - 2) / (2 * u ^ 2)))
      (𝓝[>] 0) (𝓝 (M ^ 2 * (2 * S₂ / 2))) :=
    hlim.const_mul (M ^ 2)
  have hres := ge_of_tendsto hlim_M (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) => hineq u hu)
  have hsimp : M ^ 2 * (2 * S₂ / 2) = M ^ 2 * S₂ := by ring
  rw [hsimp] at hres
  exact hres

/-- **Lemma 1 (Section 2, equation (3)) — Balanced Perturbation Inequality:**
Let `V : (ι → ℂ) →ₗ[ℂ] H`, `1 < p < 2`, `γ = 2 / p - 1`, `M ≥ 0` with
`∀ w, ‖V w‖ ≤ M * (∑ j, ‖w j‖^p)^(1/p)`, `∑ ‖c j‖^p = 1`, `‖V c‖ = M`.
If `∀ j, ‖lam j‖ = 1` and `∑ j, (‖c j‖^p : ℂ) * lam j = 0`, then
`‖V (c * lam)‖^2 + γ^2 * ‖V (c * conj lam)‖^2 ≤ (1 - γ) * M^2`. -/
theorem balanced_perturbation_ineq {ι : Type*} [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p M : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hM : 0 ≤ M)
    (V : (ι → ℂ) →ₗ[ℂ] H)
    (hV : ∀ w : ι → ℂ, ‖V w‖ ≤ M * (∑ j : ι, ‖w j‖ ^ p) ^ (1 / p))
    {c : ι → ℂ} (hc_norm : ∑ j : ι, ‖c j‖ ^ p = 1) (hc_max : ‖V c‖ = M)
    {lam : ι → ℂ} (hlam_unit : ∀ j, ‖lam j‖ = 1)
    (hlam_bal : ∑ j : ι, ((‖c j‖ ^ p : ℝ) : ℂ) * lam j = 0) :
    let γ := 2 / p - 1
    ‖V (fun j => c j * lam j)‖ ^ 2 +
      γ ^ 2 * ‖V (fun j => c j * starRingEnd ℂ (lam j))‖ ^ 2 ≤
      (1 - γ) * M ^ 2 := by
  intro γ
  have hp0 : 0 < p := by linarith
  have hconj_bal : ∑ j : ι, ((‖c j‖ ^ p : ℝ) : ℂ) * starRingEnd ℂ (lam j) = 0 := by
    have h := congrArg (starRingEnd ℂ) hlam_bal
    simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero] at h
    exact h
  let h₁ : ι → ℂ := fun j => lam j + (γ : ℂ) * starRingEnd ℂ (lam j)
  let h₂ : ι → ℂ := fun j => Complex.I * lam j + (γ : ℂ) * starRingEnd ℂ (Complex.I * lam j)
  have hh₁_bal : ∑ j : ι, ((‖c j‖ ^ p : ℝ) : ℂ) * h₁ j = 0 := by
    dsimp [h₁]
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (γ : ℂ), mul_assoc,
      ← Finset.mul_sum, hlam_bal, hconj_bal, mul_zero, add_zero]
  have hh₂_bal : ∑ j : ι, ((‖c j‖ ^ p : ℝ) : ℂ) * h₂ j = 0 := by
    have h2_eq : ∀ j, ((‖c j‖ ^ p : ℝ) : ℂ) * h₂ j =
        Complex.I * (((‖c j‖ ^ p : ℝ) : ℂ) * lam j) +
        (-(Complex.I * (γ : ℂ))) * (((‖c j‖ ^ p : ℝ) : ℂ) * starRingEnd ℂ (lam j)) := by
      intro j; dsimp [h₂]; rw [map_mul, Complex.conj_I]; ring
    simp_rw [h2_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hlam_bal, hconj_bal, mul_zero, add_zero]
  have hb₁ := directional_second_variation hp1 hM V hV hc_norm hc_max hh₁_bal
  have hb₂ := directional_second_variation hp1 hM V hV hc_norm hc_max hh₂_bal
  -- LHS sum: `‖x + γ y‖^2 + ‖I • (x - γ y)‖^2 = 2 (‖x‖^2 + γ^2 ‖y‖^2)`
  set x : H := V (fun j => c j * lam j)
  set y : H := V (fun j => c j * starRingEnd ℂ (lam j))
  have hVh₁ : V (fun j => c j * h₁ j) = x + (γ : ℂ) • y := by
    have hfun : (fun j => c j * h₁ j) =
        (fun j => c j * lam j) + (γ : ℂ) • (fun j => c j * starRingEnd ℂ (lam j)) := by
      ext j; simp [h₁, mul_add]; ring
    rw [hfun, V.map_add, V.map_smul]
  have hVh₂ : V (fun j => c j * h₂ j) = Complex.I • (x - (γ : ℂ) • y) := by
    have hfun : (fun j => c j * h₂ j) =
        Complex.I • ((fun j => c j * lam j) - (γ : ℂ) • (fun j => c j * starRingEnd ℂ (lam j))) := by
      ext j; simp [h₂, mul_add, map_mul, Complex.conj_I]; ring
    rw [hfun, V.map_smul, V.map_sub, V.map_smul]
  have hlhs : ‖V (fun j => c j * h₁ j)‖ ^ 2 + ‖V (fun j => c j * h₂ j)‖ ^ 2 =
      2 * (‖x‖ ^ 2 + γ ^ 2 * ‖y‖ ^ 2) := by
    rw [hVh₁, hVh₂, norm_smul, Complex.norm_I, one_mul]
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) x ((γ : ℂ) • y)
    have hγ_norm : ‖(γ : ℂ) • y‖ ^ 2 = γ ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hγ_norm] at hpar
    linarith
  -- RHS sum: pointwise `(p - 1)(Re h₁^2 + Re h₂^2) + (Im h₁^2 + Im h₂^2) = 2 (1 - γ)`
  have hrhs_pt : ∀ j : ι,
      ((p - 1) * (h₁ j).re ^ 2 + (h₁ j).im ^ 2) +
      ((p - 1) * (h₂ j).re ^ 2 + (h₂ j).im ^ 2) = 2 * (1 - γ) := by
    intro j
    have hnorm_sq : (lam j).re ^ 2 + (lam j).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (lam j)
      rw [hlam_unit j, one_pow, Complex.normSq_apply] at h
      linarith
    have hr1 : (h₁ j).re = (1 + γ) * (lam j).re := by
      dsimp [h₁]; simp [Complex.mul_re]; ring
    have hi1 : (h₁ j).im = (1 - γ) * (lam j).im := by
      dsimp [h₁]; simp [Complex.mul_im]; ring
    have hr2 : (h₂ j).re = -(1 + γ) * (lam j).im := by
      dsimp [h₂]; simp [map_mul, Complex.conj_I, Complex.mul_re]; ring
    have hi2 : (h₂ j).im = (1 - γ) * (lam j).re := by
      dsimp [h₂]; simp [map_mul, Complex.conj_I, Complex.mul_im]; ring
    rw [hr1, hi1, hr2, hi2]
    have hcoeff : (p - 1) * (1 + γ) ^ 2 + (1 - γ) ^ 2 = 2 * (1 - γ) := by
      dsimp [γ]
      field_simp [hp0.ne']
      ring
    linear_combination ((p - 1) * (1 + γ) ^ 2 + (1 - γ) ^ 2) * hnorm_sq + hcoeff
  have hrhs : (M ^ 2 * ∑ j : ι, ‖c j‖ ^ p * ((p - 1) * (h₁ j).re ^ 2 + (h₁ j).im ^ 2)) +
      (M ^ 2 * ∑ j : ι, ‖c j‖ ^ p * ((p - 1) * (h₂ j).re ^ 2 + (h₂ j).im ^ 2)) =
      2 * ((1 - γ) * M ^ 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hsum : ∑ j : ι, (‖c j‖ ^ p * ((p - 1) * (h₁ j).re ^ 2 + (h₁ j).im ^ 2) +
        ‖c j‖ ^ p * ((p - 1) * (h₂ j).re ^ 2 + (h₂ j).im ^ 2)) = 2 * (1 - γ) := by
      have hterm : ∀ j : ι,
          ‖c j‖ ^ p * ((p - 1) * (h₁ j).re ^ 2 + (h₁ j).im ^ 2) +
          ‖c j‖ ^ p * ((p - 1) * (h₂ j).re ^ 2 + (h₂ j).im ^ 2) =
          ‖c j‖ ^ p * (2 * (1 - γ)) := fun j => by rw [← mul_add, hrhs_pt j]
      simp_rw [hterm, ← Finset.sum_mul, hc_norm, one_mul]
    rw [hsum]; ring
  linarith

end Lemma1

section Lemma2

/-- Möbius automorphism of the unit circle `q_t(v) = ((1 + t) v - 1) / (1 + t - v)`. -/
def mobius (t : ℝ) (v : ℂ) : ℂ :=
  (((1 + t : ℝ) : ℂ) * v - 1) / (((1 + t : ℝ) : ℂ) - v)

theorem mobius_denom_ne_zero {t : ℝ} (ht : 0 < t) {v : ℂ} (hv : ‖v‖ = 1) :
    ((1 + t : ℝ) : ℂ) - v ≠ 0 := by
  intro h
  have h1 : v = ((1 + t : ℝ) : ℂ) := (sub_eq_zero.mp h).symm
  rw [h1, Complex.norm_of_nonneg (by linarith)] at hv
  linarith

theorem norm_mobius_eq_one {t : ℝ} (ht : 0 < t) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖mobius t v‖ = 1 := by
  have hne := mobius_denom_ne_zero ht hv
  have hv_conj : starRingEnd ℂ v = v⁻¹ := by
    have hmul : v * starRingEnd ℂ v = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  unfold mobius
  rw [norm_div]
  have hnum : ‖((1 + t : ℝ) : ℂ) * v - 1‖ = ‖((1 + t : ℝ) : ℂ) - v‖ := by
    have heq : ((1 + t : ℝ) : ℂ) * v - 1 = v * starRingEnd ℂ (((1 + t : ℝ) : ℂ) - v) := by
      rw [map_sub, Complex.conj_ofReal, hv_conj, mul_sub, mul_inv_cancel₀ hv0]
      ring
    rw [heq, norm_mul, hv, one_mul, RCLike.norm_conj]
  rw [hnum, div_self (norm_ne_zero_iff.mpr hne)]

theorem mobius_sub {t : ℝ} (ht : 0 < t) {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    mobius t v - mobius t w =
      (((t * (2 + t) : ℝ) : ℂ) * (v - w)) /
        ((((1 + t : ℝ) : ℂ) - v) * (((1 + t : ℝ) : ℂ) - w)) := by
  have hdv := mobius_denom_ne_zero ht hv
  have hdw := mobius_denom_ne_zero ht hw
  unfold mobius
  field_simp [hdv, hdw]
  push_cast
  ring

theorem one_add_mobius {t : ℝ} (ht : 0 < t) {v : ℂ} (hv : ‖v‖ = 1) :
    1 + mobius t v = ((t : ℂ) * (1 + v)) / (((1 + t : ℝ) : ℂ) - v) := by
  have hdv := mobius_denom_ne_zero ht hv
  unfold mobius
  field_simp [hdv]
  push_cast
  ring

/-- Directional derivative of `t ↦ Real.log (‖z - t • v‖ ^ 2)` at `t = 0` for `z ≠ 0`. -/
private theorem hasDerivAt_log_norm_sub_sq {z v : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (‖z - (t : ℂ) * v‖ ^ 2))
      (-2 * (v * z⁻¹).re) 0 := by
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hfn : ∀ t : ℝ, ‖z - (t : ℂ) * v‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * t * (v * starRingEnd ℂ z).re + t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  simp_rw [hfn]
  have hinner : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 - 2 * t * (v * starRingEnd ℂ z).re + t ^ 2 * ‖v‖ ^ 2)
      (-2 * (v * starRingEnd ℂ z).re) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 - 2 * t * (v * starRingEnd ℂ z).re)
        (-(2 * 1 * (v * starRingEnd ℂ z).re)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const _).const_sub _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * ‖v‖ ^ 2) (2 * (0 : ℝ) ^ 1 * ‖v‖ ^ 2) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
    refine (h1.add h2).congr_deriv ?_; ring
  have hlog := hinner.log (by simpa using hz2)
  refine hlog.congr_deriv ?_
  have hinv : z⁻¹ = starRingEnd ℂ z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [eq_div_iff (by exact_mod_cast hz2)]
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  have hre : (v * z⁻¹).re = (v * starRingEnd ℂ z).re / ‖z‖ ^ 2 := by
    rw [hinv, ← mul_div_assoc, Complex.div_ofReal_re]
  rw [hre]; ring

/-- Directional derivative of `t ↦ Real.log (1 - ‖a + t • v‖ ^ 2)` at `t = 0` for `‖a‖ < 1`. -/
private theorem hasDerivAt_log_one_sub_norm_sq {a v : ℂ} (ha : ‖a‖ < 1) :
    HasDerivAt (fun t : ℝ => Real.log (1 - ‖a + (t : ℂ) * v‖ ^ 2))
      (-2 * (v * starRingEnd ℂ a).re / (1 - ‖a‖ ^ 2)) 0 := by
  have hden : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
  have hfn : ∀ t : ℝ, 1 - ‖a + (t : ℂ) * v‖ ^ 2 =
      (1 - ‖a‖ ^ 2) - 2 * t * (v * starRingEnd ℂ a).re - t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  simp_rw [hfn]
  have hinner : HasDerivAt
      (fun t : ℝ => (1 - ‖a‖ ^ 2) - 2 * t * (v * starRingEnd ℂ a).re - t ^ 2 * ‖v‖ ^ 2)
      (-2 * (v * starRingEnd ℂ a).re) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - ‖a‖ ^ 2) - 2 * t * (v * starRingEnd ℂ a).re)
        (-(2 * 1 * (v * starRingEnd ℂ a).re)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const _).const_sub _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * ‖v‖ ^ 2) (2 * (0 : ℝ) ^ 1 * ‖v‖ ^ 2) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
    refine (h1.sub h2).congr_deriv ?_; ring
  have hlog := hinner.log (by simpa using hden)
  refine hlog.congr_deriv ?_
  simp

/-- **Lemma 2 (Section 2, equation (4)) — Möbius Circle Balancing:**
Suppose `θ : ι → Real.Angle` are distinct (`Injective θ`), `s`-separated (`0 < s`), lying in an
arc of angular diameter `ℓ < 1 / 4`, and `μ : ι → ℝ` is a probability distribution with
`∀ j, μ j ≤ 1 / 4`. Then there exist `ζ : Real.Angle` and `t : ℝ` such that
`s / (4 * π) ≤ t`, `t ≤ 3 * ℓ`, and `∑ j, (μ j : ℂ) * mobius t (unitVec (θ j - ζ)) = 0`. -/
theorem mobius_circle_balancing {ι : Type*} [Fintype ι]
    {θ : ι → Real.Angle} (hinj : Function.Injective θ)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ_lt : ℓ < 1 / 4)
    (harc : ∀ i j : ι, angDist (θ i) (θ j) ≤ ℓ)
    (hsep : ∀ i j : ι, i ≠ j → s ≤ angDist (θ i) (θ j))
    {μ : ι → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : ∑ j : ι, μ j = 1)
    (hμ_max : ∀ j, μ j ≤ 1 / 4) :
    ∃ (ζ : Real.Angle) (t : ℝ),
      s / (4 * π) ≤ t ∧ t ≤ 3 * ℓ ∧
      ∑ j : ι, (μ j : ℂ) * mobius t (unitVec (θ j - ζ)) = 0 := by
  classical
  -- `ι` is nonempty (in fact has at least 4 elements since `∑ μ = 1` and `μ ≤ 1/4`)
  have hι_ne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Finset.univ_eq_empty] at hμ_sum
  let u : ι → ℂ := fun j => unitVec (θ j)
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j => norm_unitVec (θ j)
  have hℓ_nn : 0 ≤ ℓ := by
    obtain ⟨j₀⟩ := hι_ne
    have := harc j₀ j₀; rwa [angDist_self] at this
  -- Pairwise chord separation `‖u i - u j‖ ≥ (2 / π) * s`
  set d_min : ℝ := (2 / π) * s
  have hd_min_pos : 0 < d_min := by positivity
  have hu_sep : ∀ i j : ι, i ≠ j → d_min ≤ ‖u i - u j‖ := fun i j hij =>
    (mul_le_mul_of_nonneg_left (hsep i j hij) (by positivity)).trans
      (unitVec_chord_bounds (θ i) (θ j)).1
  -- Objective function `Φ(a) = ∑ μ_j log(‖u_j - a‖^2) - log(1 - ‖a‖^2)` on the open unit disk
  let Φ : ℂ → ℝ := fun a =>
    (∑ j : ι, μ j * Real.log (‖u j - a‖ ^ 2)) - Real.log (1 - ‖a‖ ^ 2)
  have hΦ_0 : Φ 0 = 0 := by
    dsimp [Φ]; simp [hu_norm]
  -- Boundary coercivity: `Φ a → +∞` as `‖a‖ → 1⁻`, explicitly `Φ a > 0` for `1 - ‖a‖ < δ₀`
  let C_low : ℝ := 2 * min 0 (Real.log (d_min / 2)) - Real.log 2
  set δ₀ : ℝ := min (1 / 2) (Real.exp (2 * C_low - 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hcoercive : ∀ a : ℂ, 1 - δ₀ ≤ ‖a‖ → ‖a‖ < 1 → 0 < Φ a := by
    intro a ha_ge ha_lt
    set δ := 1 - ‖a‖
    have hδ_pos' : 0 < δ := by dsimp [δ]; linarith
    have hδ_le : δ ≤ δ₀ := by dsimp [δ]; linarith
    have hδ_le1 : δ ≤ 1 := by linarith
    have hlogδ_le0 : Real.log δ ≤ 0 := Real.log_nonpos hδ_pos'.le hδ_le1
    -- Pick `j₀` minimizing `‖u j - a‖`
    obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ (fun j => ‖u j - a‖)
      Finset.univ_nonempty
    have hterm_j0 : (1 / 2 : ℝ) * Real.log δ ≤ μ j₀ * Real.log (‖u j₀ - a‖ ^ 2) := by
      have hdist_ge : δ ≤ ‖u j₀ - a‖ := by
        have htri := norm_sub_norm_le (u j₀) a
        rw [hu_norm j₀] at htri; dsimp [δ]; linarith
      have hlog_ge : 2 * Real.log δ ≤ Real.log (‖u j₀ - a‖ ^ 2) := by
        rw [Real.log_pow, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hδ_pos' hdist_ge) (by norm_num)
      calc
        (1 / 2 : ℝ) * Real.log δ = (1 / 4 : ℝ) * (2 * Real.log δ) := by ring
        _ ≤ μ j₀ * (2 * Real.log δ) := by nlinarith [hμ_max j₀]
        _ ≤ μ j₀ * Real.log (‖u j₀ - a‖ ^ 2) := mul_le_mul_of_nonneg_left hlog_ge (hμ_nn j₀)
    have hterm_other : ∀ j : ι, j ≠ j₀ →
        μ j * (2 * min 0 (Real.log (d_min / 2))) ≤ μ j * Real.log (‖u j - a‖ ^ 2) := by
      intro j hj
      have hdist : d_min / 2 ≤ ‖u j - a‖ := by
        have h1 := hu_sep j j₀ hj
        have h2 : ‖u j - u j₀‖ ≤ ‖u j - a‖ + ‖u j₀ - a‖ := by
          have : u j - u j₀ = (u j - a) - (u j₀ - a) := by ring
          rw [this]; exact norm_sub_le _ _
        have h3 : ‖u j₀ - a‖ ≤ ‖u j - a‖ := hj₀_min j (Finset.mem_univ j)
        linarith
      have hlog_ge : 2 * Real.log (d_min / 2) ≤ Real.log (‖u j - a‖ ^ 2) := by
        rw [Real.log_pow, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hdist) (by norm_num)
      have hmin_le : 2 * min 0 (Real.log (d_min / 2)) ≤ 2 * Real.log (d_min / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      exact mul_le_mul_of_nonneg_left (hmin_le.trans hlog_ge) (hμ_nn j)
    have hsum_ge : (1 / 2 : ℝ) * Real.log δ + 2 * min 0 (Real.log (d_min / 2)) ≤
        ∑ j : ι, μ j * Real.log (‖u j - a‖ ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have herase : (∑ j ∈ Finset.univ.erase j₀, μ j) * (2 * min 0 (Real.log (d_min / 2))) ≤
          ∑ j ∈ Finset.univ.erase j₀, μ j * Real.log (‖u j - a‖ ^ 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj => hterm_other j (Finset.mem_erase.mp hj).1
      have hsum_le1 : ∑ j ∈ Finset.univ.erase j₀, μ j ≤ 1 := by
        have := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ j₀)
        linarith [hμ_nn j₀]
      have hmin_le0 : 2 * min 0 (Real.log (d_min / 2)) ≤ 0 := by nlinarith [min_le_left 0 (Real.log (d_min / 2))]
      have h1 : 2 * min 0 (Real.log (d_min / 2)) ≤
          (∑ j ∈ Finset.univ.erase j₀, μ j) * (2 * min 0 (Real.log (d_min / 2))) := by
        nlinarith
      linarith
    have hlog_disk : Real.log (1 - ‖a‖ ^ 2) ≤ Real.log 2 + Real.log δ := by
      have h1 : 1 - ‖a‖ ^ 2 ≤ 2 * δ := by dsimp [δ]; nlinarith [norm_nonneg a]
      have h2 := Real.log_le_log (by nlinarith [norm_nonneg a]) h1
      rwa [Real.log_mul two_ne_zero hδ_pos'.ne'] at h2
    have hlogδ_lt : Real.log δ ≤ 2 * C_low - 2 := by
      have h1 : δ ≤ Real.exp (2 * C_low - 2) := hδ_le.trans (min_le_right _ _)
      have h2 := Real.log_le_log hδ_pos' h1
      rwa [Real.log_exp] at h2
    dsimp [Φ, C_low] at hlogδ_lt ⊢
    linarith
  -- Minimize `Φ` on the compact closed ball `closedBall 0 (1 - δ₀ / 2)`
  set r₀ : ℝ := 1 - δ₀ / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt1 : r₀ < 1 := by dsimp [r₀]; linarith
  have hΦ_cont : ContinuousOn Φ (Metric.closedBall (0 : ℂ) r₀) := by
    have hsum_c : ContinuousOn (fun z : ℂ => ∑ j : ι, μ j * Real.log (‖u j - z‖ ^ 2))
        (Metric.closedBall (0 : ℂ) r₀) := by
      have hterm_c : ∀ j : ι, ContinuousOn (fun z : ℂ => μ j * Real.log (‖u j - z‖ ^ 2))
          (Metric.closedBall (0 : ℂ) r₀) := fun j => by
        refine ContinuousOn.mul continuousOn_const ?_
        intro a ha
        have ha_norm : ‖a‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using ha
        have ha_lt1 : ‖a‖ < 1 := ha_norm.trans_lt hr₀_lt1
        have hne : ‖u j - a‖ ^ 2 ≠ 0 := by
          have : 0 < ‖u j - a‖ := by
            have := norm_sub_norm_le (u j) a; rw [hu_norm j] at this; linarith
          positivity
        exact ((((continuousAt_const.sub continuousAt_id).norm).pow 2).log hne).continuousWithinAt
      have hind : ∀ S : Finset ι, ContinuousOn (fun z : ℂ => ∑ j ∈ S, μ j * Real.log (‖u j - z‖ ^ 2))
          (Metric.closedBall (0 : ℂ) r₀) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuousOn_const
        | insert j S hj ih =>
          have heq : (fun z : ℂ => ∑ k ∈ insert j S, μ k * Real.log (‖u k - z‖ ^ 2)) =
              (fun z : ℂ => μ j * Real.log (‖u j - z‖ ^ 2) + ∑ k ∈ S, μ k * Real.log (‖u k - z‖ ^ 2)) := by
            ext z; exact Finset.sum_insert hj
          rw [heq]
          exact (hterm_c j).add ih
      exact hind Finset.univ
    have hdisk_c : ContinuousOn (fun z : ℂ => Real.log (1 - ‖z‖ ^ 2))
        (Metric.closedBall (0 : ℂ) r₀) := by
      intro a ha
      have ha_norm : ‖a‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using ha
      have ha_lt1 : ‖a‖ < 1 := ha_norm.trans_lt hr₀_lt1
      have hne : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
      exact ((continuousAt_const.sub (continuousAt_id.norm.pow 2)).log hne).continuousWithinAt
    exact hsum_c.sub hdisk_c
  have hball_ne : (Metric.closedBall (0 : ℂ) r₀).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr₀_pos.le⟩
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ :=
    (isCompact_closedBall (0 : ℂ) r₀).exists_isMinOn hball_ne hΦ_cont
  have ha₀_norm_le : ‖a₀‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using ha₀_mem
  have ha₀_lt1 : ‖a₀‖ < 1 := ha₀_norm_le.trans_lt hr₀_lt1
  -- Show `‖a₀‖ < 1 - δ₀ < r₀`, so `a₀` is an interior local minimum!
  have ha₀_strict : ‖a₀‖ < r₀ := by
    by_contra hge
    push Not at hge
    have hge' : 1 - δ₀ ≤ ‖a₀‖ := by dsimp [r₀] at hge; linarith
    have hpos := hcoercive a₀ hge' ha₀_lt1
    have hle0 : Φ a₀ ≤ Φ 0 := ha₀_min (Metric.mem_closedBall_self hr₀_pos.le)
    rw [hΦ_0] at hle0
    linarith
  -- Differentiate `t ↦ Φ (a₀ + t • v)` at `t = 0` for any `v : ℂ` -> derivative is `0`!
  have hdir0 : ∀ v : ℂ,
      (v * (starRingEnd ℂ a₀ / ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) - ∑ j : ι, (μ j : ℂ) * (u j - a₀)⁻¹)).re = 0 := by
    intro v
    have hderiv_v : HasDerivAt (fun t : ℝ => Φ (a₀ + (t : ℂ) * v))
        (2 * (v * (starRingEnd ℂ a₀ / ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) -
          ∑ j : ι, (μ j : ℂ) * (u j - a₀)⁻¹)).re) 0 := by
      have hsum_d : HasDerivAt (fun t : ℝ => ∑ j : ι, μ j * Real.log (‖u j - (a₀ + (t : ℂ) * v)‖ ^ 2))
          (∑ j : ι, μ j * (-2 * (v * (u j - a₀)⁻¹).re)) 0 := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hne : u j - a₀ ≠ 0 := by
          intro h0
          have heq : u j = a₀ := sub_eq_zero.mp h0
          have := hu_norm j; rw [heq] at this; linarith
        have hrew : ∀ t : ℝ, u j - (a₀ + (t : ℂ) * v) = (u j - a₀) - (t : ℂ) * v := fun t => by ring
        simp_rw [hrew]
        exact (hasDerivAt_log_norm_sub_sq hne).const_mul (μ j)
      have hdisk_d := hasDerivAt_log_one_sub_norm_sq ha₀_lt1 (v := v)
      refine (hsum_d.sub hdisk_d).congr_deriv ?_
      rw [mul_sub, Finset.mul_sum, Complex.sub_re, Complex.re_sum, ← mul_div_assoc,
        Complex.div_ofReal_re]
      have hsum_re : ∑ j : ι, (v * ((μ j : ℂ) * (u j - a₀)⁻¹)).re =
          ∑ j : ι, μ j * (v * (u j - a₀)⁻¹).re := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hsum_re]
      have hsum2 : ∑ j : ι, μ j * (-2 * (v * (u j - a₀)⁻¹).re) =
          -2 * ∑ j : ι, μ j * (v * (u j - a₀)⁻¹).re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum2]; ring
    have hlocal_min : IsLocalMin (fun t : ℝ => Φ (a₀ + (t : ℂ) * v)) 0 := by
      have hgap : 0 < r₀ - ‖a₀‖ := sub_pos.mpr ha₀_strict
      have hball_nhds : Metric.ball (0 : ℝ) ((r₀ - ‖a₀‖) / (‖v‖ + 1)) ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (by positivity)
      refine Filter.mem_of_superset hball_nhds fun t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hmem : a₀ + (t : ℂ) * v ∈ Metric.closedBall (0 : ℂ) r₀ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖a₀ + (t : ℂ) * v‖ ≤ ‖a₀‖ + |t| * ‖v‖ := by
          calc
            ‖a₀ + (t : ℂ) * v‖ ≤ ‖a₀‖ + ‖(t : ℂ) * v‖ := norm_add_le _ _
            _ = ‖a₀‖ + |t| * ‖v‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 : |t| * ‖v‖ ≤ r₀ - ‖a₀‖ := by
          have hv1 : ‖v‖ ≤ ‖v‖ + 1 := by linarith
          calc
            |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left hv1 (abs_nonneg t)
            _ ≤ ((r₀ - ‖a₀‖) / (‖v‖ + 1)) * (‖v‖ + 1) :=
              mul_le_mul_of_nonneg_right ht.le (by positivity)
            _ = r₀ - ‖a₀‖ := div_mul_cancel₀ _ (by positivity)
        linarith
      simpa using ha₀_min hmem
    have h0 := hlocal_min.hasDerivAt_eq_zero hderiv_v
    linarith
  -- From `Re(1 * w) = 0` and `Re(I * w) = 0`, deduce `w = 0`
  have hw_zero : starRingEnd ℂ a₀ / ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : ι, (μ j : ℂ) * (u j - a₀)⁻¹ := by
    set w := starRingEnd ℂ a₀ / ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) - ∑ j : ι, (μ j : ℂ) * (u j - a₀)⁻¹
    have hre : w.re = 0 := by simpa [w] using hdir0 1
    have him : w.im = 0 := by
      have hI := hdir0 Complex.I
      simp only [w, Complex.I_mul, Complex.neg_re, neg_eq_zero] at hI
      exact hI
    exact sub_eq_zero.mp (Complex.ext hre him)
  -- Conjugate and rearrange to `∑ μ_j (u_j - a₀) / (1 - conj a₀ * u_j) = 0`
  have hbal_a₀ : ∑ j : ι, (μ j : ℂ) * ((u j - a₀) / (1 - starRingEnd ℂ a₀ * u j)) = 0 := by
    have hconj := congrArg (starRingEnd ℂ) hw_zero
    simp only [map_div₀, Complex.conj_ofReal, starRingEnd_self_apply, map_sum, map_mul,
      map_inv₀, map_sub] at hconj
    have hden_ne : ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have : 1 - ‖a₀‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a₀]
      exact_mod_cast this
    have hterm_eq : ∀ j : ι, (starRingEnd ℂ (u j) - starRingEnd ℂ a₀)⁻¹ =
        u j / (1 - starRingEnd ℂ a₀ * u j) := by
      intro j
      have hu_mul : u j * starRingEnd ℂ (u j) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm j]; norm_num
      have hne1 : 1 - starRingEnd ℂ a₀ * u j ≠ 0 := by
        intro h0
        have heq : starRingEnd ℂ a₀ * u j = 1 := (sub_eq_zero.mp h0).symm
        have := congrArg norm heq
        rw [norm_mul, RCLike.norm_conj, hu_norm j, mul_one, norm_one] at this
        linarith
      have hne2 : starRingEnd ℂ (u j) - starRingEnd ℂ a₀ ≠ 0 := by
        intro h0
        have heq : starRingEnd ℂ (u j) = starRingEnd ℂ a₀ := sub_eq_zero.mp h0
        have := congrArg norm heq
        rw [RCLike.norm_conj, RCLike.norm_conj, hu_norm j] at this
        linarith
      rw [inv_eq_one_div, div_eq_div_iff hne2 hne1]
      linear_combination -hu_mul
    simp_rw [hterm_eq] at hconj
    have hmul := congrArg (fun z : ℂ => ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * z - a₀) hconj
    rw [mul_div_cancel₀ _ hden_ne, sub_self, Finset.mul_sum] at hmul
    have ha₀_sum : a₀ = ∑ j : ι, (μ j : ℂ) * a₀ := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hμ_sum, Complex.ofReal_one, one_mul]
    have hdiff0 : (∑ j : ι, ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * ((μ j : ℂ) * (u j / (1 - starRingEnd ℂ a₀ * u j)))) -
        (∑ j : ι, (μ j : ℂ) * a₀) = 0 := by
      rw [← ha₀_sum]; exact hmul.symm
    rw [← Finset.sum_sub_distrib] at hdiff0
    rw [← hdiff0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne1 : 1 - starRingEnd ℂ a₀ * u j ≠ 0 := by
      intro h0
      have heq : starRingEnd ℂ a₀ * u j = 1 := (sub_eq_zero.mp h0).symm
      have := congrArg norm heq
      rw [norm_mul, RCLike.norm_conj, hu_norm j, mul_one, norm_one] at this
      linarith
    have ha₀_sq : ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) = 1 - a₀ * starRingEnd ℂ a₀ := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [ha₀_sq]
    have hmul_sub : (1 - a₀ * starRingEnd ℂ a₀) * ((μ j : ℂ) * (u j / (1 - starRingEnd ℂ a₀ * u j))) -
        (μ j : ℂ) * a₀ =
        ((μ j : ℂ) * ((1 - a₀ * starRingEnd ℂ a₀) * u j - a₀ * (1 - starRingEnd ℂ a₀ * u j))) /
          (1 - starRingEnd ℂ a₀ * u j) := by
      rw [eq_div_iff hne1]
      have hcancel : (u j / (1 - starRingEnd ℂ a₀ * u j)) * (1 - starRingEnd ℂ a₀ * u j) = u j :=
        div_mul_cancel₀ _ hne1
      linear_combination ((1 - a₀ * starRingEnd ℂ a₀) * (μ j : ℂ)) * hcancel
    rw [hmul_sub, ← mul_div_assoc]
    congr 1
    ring
  -- Show `a₀ ≠ 0` since all `u j` lie in an arc of length `ℓ < 1 / 4 < π / 2`
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    rw [h0] at hbal_a₀
    simp only [sub_zero, map_zero, zero_mul, div_one] at hbal_a₀
    obtain ⟨j₀⟩ := hι_ne
    have hrot := congrArg (fun z : ℂ => (starRingEnd ℂ (u j₀) * z).re) hbal_a₀
    rw [mul_zero, Complex.zero_re, Finset.mul_sum, Complex.re_sum] at hrot
    have hpos_sum : 0 < ∑ j : ι, (starRingEnd ℂ (u j₀) * ((μ j : ℂ) * u j)).re := by
      have hterm_ge : ∀ j : ι, μ j * Real.cos (1 / 4) ≤
          (starRingEnd ℂ (u j₀) * ((μ j : ℂ) * u j)).re := by
        intro j
        have hrew : (starRingEnd ℂ (u j₀) * ((μ j : ℂ) * u j)).re =
            μ j * (starRingEnd ℂ (u j₀) * u j).re := by
          rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (hμ_nn j)
        have heq : starRingEnd ℂ (u j₀) * u j = unitVec (θ j - θ j₀) := by
          dsimp [u]; rw [unitVec_sub, ← unitVec_neg, ← unitVec_conj, mul_comm]
        rw [heq]
        unfold unitVec
        rw [Complex.exp_ofReal_mul_I_re, ← Real.cos_abs ((θ j - θ j₀).toReal)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.two_le_pi])
          ((harc j j₀).trans hℓ_lt.le)
      have hcos_pos : 0 < Real.cos (1 / 4) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      calc
        0 < Real.cos (1 / 4) := hcos_pos
        _ = (∑ j : ι, μ j) * Real.cos (1 / 4) := by rw [hμ_sum, one_mul]
        _ = ∑ j : ι, μ j * Real.cos (1 / 4) := Finset.sum_mul _ _ _
        _ ≤ ∑ j : ι, (starRingEnd ℂ (u j₀) * ((μ j : ℂ) * u j)).re := Finset.sum_le_sum fun j _ => hterm_ge j
    linarith
  -- Write `a₀ = (1 / (1 + t)) • unitVec ζ` with `t = 1 / ‖a₀‖ - 1 > 0`
  have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_ne
  set t : ℝ := ‖a₀‖⁻¹ - 1
  have ht_pos : 0 < t := by
    dsimp [t]; have : 1 < ‖a₀‖⁻¹ := one_lt_inv₀ ha₀_pos |>.mpr ha₀_lt1; linarith
  have h1pt : 1 + t = ‖a₀‖⁻¹ := by dsimp [t]; ring
  set ζc : ℂ := a₀ / (‖a₀‖ : ℂ)
  have hζc_norm : ‖ζc‖ = 1 := by
    dsimp [ζc]; rw [norm_div, Complex.norm_of_nonneg ha₀_pos.le, div_self ha₀_pos.ne']
  set ζ : Real.Angle := (ζc.arg : Real.Angle)
  have hζ_eq : unitVec ζ = ζc := unitVec_arg_eq hζc_norm
  have ha₀_rep : a₀ = ((1 + t : ℝ) : ℂ)⁻¹ * unitVec ζ := by
    rw [hζ_eq, h1pt, Complex.ofReal_inv, inv_inv]
    dsimp [ζc]; field_simp [show (‖a₀‖ : ℂ) ≠ 0 by exact_mod_cast ha₀_pos.ne']
  have hbal : ∑ j : ι, (μ j : ℂ) * mobius t (unitVec (θ j - ζ)) = 0 := by
    have hterm : ∀ j : ι, (u j - a₀) / (1 - starRingEnd ℂ a₀ * u j) =
        unitVec ζ * mobius t (unitVec (θ j - ζ)) := by
      intro j
      have h1pt_ne : ((1 + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1 + t ≠ 0 by linarith)
      have hζ_mul : unitVec ζ * starRingEnd ℂ (unitVec ζ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitVec]; norm_num
      have hζ_ne : unitVec ζ ≠ 0 := unitVec_ne_zero ζ
      have hw : unitVec (θ j - ζ) = starRingEnd ℂ (unitVec ζ) * u j := by
        dsimp [u]; rw [unitVec_sub, ← unitVec_neg, ← unitVec_conj, mul_comm]
      have hden1 : 1 - starRingEnd ℂ a₀ * u j ≠ 0 := by
        intro h0
        have heq : starRingEnd ℂ a₀ * u j = 1 := (sub_eq_zero.mp h0).symm
        have := congrArg norm heq
        rw [norm_mul, RCLike.norm_conj, hu_norm j, mul_one, norm_one] at this; linarith
      have hden2 : ((1 + t : ℝ) : ℂ) - starRingEnd ℂ (unitVec ζ) * u j ≠ 0 := by
        rw [← hw]; exact mobius_denom_ne_zero ht_pos (norm_unitVec _)
      unfold mobius
      rw [ha₀_rep, map_mul, map_inv₀, Complex.conj_ofReal, hw]
      have hden1' : 1 - ((1 + t : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (unitVec ζ) * u j ≠ 0 := by
        simpa [ha₀_rep, map_mul, map_inv₀, Complex.conj_ofReal] using hden1
      rw [← mul_div_assoc, div_eq_div_iff hden1' hden2]
      have hmul : ((1 + t : ℝ) : ℂ) * ((1 + t : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ h1pt_ne
      linear_combination
        (-((1 + t : ℝ) : ℂ) * u j + starRingEnd ℂ (unitVec ζ) * u j ^ 2) * hζ_mul +
        (unitVec ζ * starRingEnd ℂ (unitVec ζ) * starRingEnd ℂ (unitVec ζ) * u j ^ 2 -
          unitVec ζ) * hmul
    simp_rw [hterm, ← mul_assoc, mul_comm _ (unitVec ζ), mul_assoc, ← Finset.mul_sum] at hbal_a₀
    exact (mul_eq_zero.mp hbal_a₀).resolve_left (unitVec_ne_zero ζ)
  -- Upper bound `t ≤ 3 * ℓ`: by balance, diameter of `{q_t(w_j)}` is `≥ 1`
  have ht_le : t ≤ 3 * ℓ := by
    obtain ⟨j₀⟩ := hι_ne
    have hdiam : ∃ j₁ : ι, 1 ≤ ‖mobius t (unitVec (θ j₀ - ζ)) - mobius t (unitVec (θ j₁ - ζ))‖ := by
      by_contra hlt
      push Not at hlt
      have h1 : (1 : ℝ) = ‖∑ j : ι, (μ j : ℂ) * (mobius t (unitVec (θ j₀ - ζ)) - mobius t (unitVec (θ j - ζ)))‖ := by
        have hsum_eq : ∑ j : ι, (μ j : ℂ) * (mobius t (unitVec (θ j₀ - ζ)) - mobius t (unitVec (θ j - ζ))) =
            mobius t (unitVec (θ j₀ - ζ)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
            hμ_sum, Complex.ofReal_one, one_mul, hbal, sub_zero]
        rw [hsum_eq, norm_mobius_eq_one ht_pos (norm_unitVec _)]
      have htri : ‖∑ j : ι, (μ j : ℂ) * (mobius t (unitVec (θ j₀ - ζ)) - mobius t (unitVec (θ j - ζ)))‖ < 1 := by
        calc
          ‖∑ j : ι, (μ j : ℂ) * (mobius t (unitVec (θ j₀ - ζ)) - mobius t (unitVec (θ j - ζ)))‖
              ≤ ∑ j : ι, ‖(μ j : ℂ) * (mobius t (unitVec (θ j₀ - ζ)) - mobius t (unitVec (θ j - ζ)))‖ :=
                norm_sum_le _ _
          _ = ∑ j : ι, μ j * ‖mobius t (unitVec (θ j₀ - ζ)) - mobius t (unitVec (θ j - ζ))‖ := by
                refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_of_nonneg (hμ_nn j)]
          _ < ∑ j : ι, μ j * 1 := by
                refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hlt j).le (hμ_nn j)) ?_
                have hpos_j : ∃ j : ι, 0 < μ j := by
                  by_contra hnone; push Not at hnone
                  have : ∑ j : ι, μ j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hnone j) (hμ_nn j)
                  linarith
                obtain ⟨j, hj⟩ := hpos_j
                exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hlt j) hj⟩
          _ = 1 := by simp [hμ_sum]
      linarith
    obtain ⟨j₁, hj₁⟩ := hdiam
    have hdiff_le : ‖mobius t (unitVec (θ j₀ - ζ)) - mobius t (unitVec (θ j₁ - ζ))‖ ≤
        (1 + 2 / t) * ℓ := by
      rw [mobius_sub ht_pos (norm_unitVec _) (norm_unitVec _), norm_div, norm_mul, norm_mul,
        Complex.norm_of_nonneg (by positivity)]
      have hden0 : t ≤ ‖((1 + t : ℝ) : ℂ) - unitVec (θ j₀ - ζ)‖ := by
        have := norm_sub_norm_le ((1 + t : ℝ) : ℂ) (unitVec (θ j₀ - ζ))
        rw [Complex.norm_of_nonneg (by linarith), norm_unitVec] at this; linarith
      have hden1 : t ≤ ‖((1 + t : ℝ) : ℂ) - unitVec (θ j₁ - ζ)‖ := by
        have := norm_sub_norm_le ((1 + t : ℝ) : ℂ) (unitVec (θ j₁ - ζ))
        rw [Complex.norm_of_nonneg (by linarith), norm_unitVec] at this; linarith
      have hchord : ‖unitVec (θ j₀ - ζ) - unitVec (θ j₁ - ζ)‖ ≤ ℓ := by
        have h1 := (unitVec_chord_bounds (θ j₀ - ζ) (θ j₁ - ζ)).2
        have h2 : angDist (θ j₀ - ζ) (θ j₁ - ζ) = angDist (θ j₀) (θ j₁) := by
          unfold angDist; congr 2; abel
        rw [h2] at h1
        exact h1.trans (harc j₀ j₁)
      calc
        t * (2 + t) * ‖unitVec (θ j₀ - ζ) - unitVec (θ j₁ - ζ)‖ /
            (‖((1 + t : ℝ) : ℂ) - unitVec (θ j₀ - ζ)‖ * ‖((1 + t : ℝ) : ℂ) - unitVec (θ j₁ - ζ)‖)
            ≤ t * (2 + t) * ℓ / (t * t) := by
              gcongr
        _ = (1 + 2 / t) * ℓ := by field_simp [ht_pos.ne']; ring
    have h1 : 1 ≤ (1 + 2 / t) * ℓ := hj₁.trans hdiff_le
    have h2 : t * (1 - ℓ) ≤ 2 * ℓ := by
      have hmul := mul_le_mul_of_nonneg_left h1 ht_pos.le
      have : t * ((1 + 2 / t) * ℓ) = (t + 2) * ℓ := by field_simp [ht_pos.ne']
      linarith
    nlinarith
  -- Lower bound `s / (4 π) ≤ t`: bound `1 = ‖∑ μ_j (1 + q_t(w_j))‖ ≤ 1/2 + 2 π t / s`
  have ht_ge : s / (4 * π) ≤ t := by
    let Near := Finset.univ.filter (fun j : ι => angDist (θ j) ζ < s / 2)
    have hNear_card : Near.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      by_contra hne
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have htri := angDist_triangle (θ i) ζ (θ j)
      rw [angDist_symm ζ (θ j)] at htri
      have hsep_ij := hsep i j hne
      linarith
    have hsum_one : ∑ j : ι, (μ j : ℂ) * (1 + mobius t (unitVec (θ j - ζ))) = 1 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← Complex.ofReal_sum, hμ_sum,
        Complex.ofReal_one, hbal, add_zero]
    have h1_le : (1 : ℝ) ≤ ∑ j : ι, μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖ := by
      calc
        (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖∑ j : ι, (μ j : ℂ) * (1 + mobius t (unitVec (θ j - ζ)))‖ := by rw [hsum_one]
        _ ≤ ∑ j : ι, ‖(μ j : ℂ) * (1 + mobius t (unitVec (θ j - ζ)))‖ := norm_sum_le _ _
        _ = ∑ j : ι, μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖ := by
              refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_of_nonneg (hμ_nn j)]
    have hnear_sum : ∑ j ∈ Near, μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖ ≤ 1 / 2 := by
      have hterm : ∀ j ∈ Near, μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖ ≤ 1 / 2 := by
        intro j _
        have hnorm2 : ‖1 + mobius t (unitVec (θ j - ζ))‖ ≤ 2 := by
          calc
            ‖1 + mobius t (unitVec (θ j - ζ))‖ ≤ ‖(1 : ℂ)‖ + ‖mobius t (unitVec (θ j - ζ))‖ :=
              norm_add_le _ _
            _ = 2 := by rw [norm_one, norm_mobius_eq_one ht_pos (norm_unitVec _)]; norm_num
        nlinarith [hμ_max j, hμ_nn j]
      calc
        ∑ j ∈ Near, μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖
            ≤ ∑ _j ∈ Near, (1 / 2 : ℝ) := Finset.sum_le_sum hterm
        _ = (Near.card : ℝ) * (1 / 2) := by simp
        _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hNear_card) (by norm_num)
        _ = 1 / 2 := one_mul _
    have hfar_sum : ∑ j ∈ Finset.univ \ Near, μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖ ≤
        2 * π * t / s := by
      have hterm : ∀ j ∈ Finset.univ \ Near,
          μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖ ≤ μ j * (2 * π * t / s) := by
        intro j hj
        have hnot : ¬ (angDist (θ j) ζ < s / 2) := fun h =>
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have hdist : s / 2 ≤ angDist (θ j) ζ := not_lt.mp hnot
        have hchord := chord_lower_one_add ht_pos.le (θ j - ζ)
        have hang_eq : angDist (θ j - ζ) 0 = angDist (θ j) ζ := by simp [angDist]
        rw [hang_eq] at hchord
        have hden : s / π ≤ ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - ζ)‖ := by
          have : (2 / π) * (s / 2) = s / π := by ring
          rw [← this]
          exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans hchord
        have hq_bound : ‖1 + mobius t (unitVec (θ j - ζ))‖ ≤ 2 * π * t / s := by
          rw [one_add_mobius ht_pos (norm_unitVec _), norm_div, norm_mul,
            Complex.norm_of_nonneg ht_pos.le]
          have hnum : ‖(1 : ℂ) + unitVec (θ j - ζ)‖ ≤ 2 := by
            calc
              ‖(1 : ℂ) + unitVec (θ j - ζ)‖ ≤ ‖(1 : ℂ)‖ + ‖unitVec (θ j - ζ)‖ := norm_add_le _ _
              _ = 2 := by rw [norm_one, norm_unitVec]; norm_num
          calc
            t * ‖(1 : ℂ) + unitVec (θ j - ζ)‖ / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - ζ)‖
                ≤ t * 2 / (s / π) := by gcongr
            _ = 2 * π * t / s := by field_simp [hs.ne', pi_pos.ne']
        exact mul_le_mul_of_nonneg_left hq_bound (hμ_nn j)
      calc
        ∑ j ∈ Finset.univ \ Near, μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖
            ≤ ∑ j ∈ Finset.univ \ Near, μ j * (2 * π * t / s) := Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.univ \ Near, μ j) * (2 * π * t / s) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 * π * t / s) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun _ _ _ => hμ_nn _).trans_eq hμ_sum
        _ = 2 * π * t / s := one_mul _
    have hsplit : ∑ j : ι, μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖ =
        (∑ j ∈ Near, μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖) +
        (∑ j ∈ Finset.univ \ Near, μ j * ‖1 + mobius t (unitVec (θ j - ζ))‖) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ Near)]
    rw [hsplit] at h1_le
    have h12 : 1 / 2 ≤ 2 * π * t / s := by linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    rw [le_div_iff₀ hs] at h12
    linarith
  exact ⟨ζ, t, ht_ge, ht_le, hbal⟩

end Lemma2

end ExactKreiss
