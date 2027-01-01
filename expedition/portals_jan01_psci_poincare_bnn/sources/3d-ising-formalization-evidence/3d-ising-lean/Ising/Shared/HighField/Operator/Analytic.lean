import Ising.Shared.Foundations.Prelude

/-!
# Holomorphic dependence on a parameter: series and radial integrals

Two general tools for stage S5 of the AOO construction (holomorphy of the scalar in the
activity `z`), for functions of one complex variable with values in a complex Banach space.

* `aoo_differentiableOn_tsum`: a series `z ↦ Σ_c T_c(z)` of holomorphic terms dominated by a
  summable family `b(z)` that depends continuously on `z` in `ℓ¹` is holomorphic (its partial
  sums converge locally uniformly);
* `aoo_norm_integral_sub_riemann_le`: the right Riemann sum with `Q` panels of a function that
  is `L`-Lipschitz on `[0, 1]` approximates its integral within `L / Q`;
* `aoo_differentiableOn_integral`: if `Ψ(z, t)` is holomorphic in `z` for every `t ∈ [0, 1]`
  and `L`-Lipschitz in `t` uniformly in `z`, then `z ↦ ∫₀¹ Ψ(z, t) dt` is holomorphic (a uniform
  limit of Riemann sums).
-/

open Filter Topology Set

namespace Ising3D

/-- **Holomorphic series with `ℓ¹`-continuous domination.** Let `T_c` be holomorphic on the
open set `U`, with `‖T_c(z)‖ ≤ b(z, c)`, where `b(z, ·)` is summable for `z ∈ U` and
`z ↦ b(z, ·)` is continuous in `ℓ¹` at every point of `U`. Then `z ↦ Σ_c T_c(z)` is
holomorphic on `U`. -/
theorem aoo_differentiableOn_tsum {γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {T : γ → ℂ → E} {b : ℂ → γ → ℝ}
    (hT : ∀ c, DifferentiableOn ℂ (T c) U) (hTb : ∀ z ∈ U, ∀ c, ‖T c z‖ ≤ b z c)
    (hb : ∀ z ∈ U, Summable (b z))
    (hcont : ∀ z₀ ∈ U, ∀ ε > 0, ∀ᶠ z in 𝓝 z₀, ∑' c, |b z c - b z₀ c| ≤ ε) :
    DifferentiableOn ℂ (fun z ↦ ∑' c, T c z) U := by
  classical
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop)
    (F := fun (S : Finset γ) z ↦ ∑ c ∈ S, T c z) ?_
    (Eventually.of_forall fun S ↦ DifferentiableOn.fun_sum fun c _ ↦ hT c) hU
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z₀ hz₀
  have hε3 : 0 < ε / 3 := by positivity
  have hS : ∀ᶠ S : Finset γ in atTop, ∑' c : {c // c ∉ S}, b z₀ c < ε / 3 :=
    (tendsto_tsum_compl_atTop_zero (b z₀)).eventually (gt_mem_nhds hε3)
  refine ⟨{z | ∑' c, |b z c - b z₀ c| ≤ ε / 3} ∩ U,
    inter_mem (nhdsWithin_le_nhds (hcont z₀ hz₀ _ hε3)) self_mem_nhdsWithin, ?_⟩
  filter_upwards [hS] with S hS z hz
  obtain ⟨hz1, hzU⟩ := hz
  have hbz := hb z hzU
  have hbz0 := hb z₀ hz₀
  have hTn : Summable fun c ↦ ‖T c z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hTb z hzU) hbz
  have hTs : Summable fun c ↦ T c z := hTn.of_norm
  have hd : Summable fun c ↦ |b z c - b z₀ c| := (hbz.sub hbz0).abs
  have hinj : Function.Injective (Subtype.val : {c // c ∉ S} → γ) := Subtype.val_injective
  have h2 : ∑' c : {c // c ∉ S}, |b z c - b z₀ c| ≤ ∑' c, |b z c - b z₀ c| :=
    tsum_comp_le_tsum_of_inj hd (fun _ ↦ abs_nonneg _) hinj
  have hz1' : ∑' c, |b z c - b z₀ c| ≤ ε / 3 := hz1
  rw [dist_eq_norm, ← hTs.sum_add_tsum_subtype_compl S, add_sub_cancel_left]
  calc ‖∑' c : {c // c ∉ S}, T c z‖
      ≤ ∑' c : {c // c ∉ S}, ‖T c z‖ := norm_tsum_le_tsum_norm (hTn.comp_injective hinj)
    _ ≤ ∑' c : {c // c ∉ S}, (b z₀ c + |b z c - b z₀ c|) :=
        (hTn.comp_injective hinj).tsum_le_tsum
          (fun c ↦ (hTb z hzU c).trans (by linarith [le_abs_self (b z c - b z₀ c)]))
          ((hbz0.comp_injective hinj).add (hd.comp_injective hinj))
    _ = (∑' c : {c // c ∉ S}, b z₀ c) + ∑' c : {c // c ∉ S}, |b z c - b z₀ c| :=
        (hbz0.comp_injective hinj).tsum_add (hd.comp_injective hinj)
    _ < ε := by linarith

/-- **Riemann sums of Lipschitz functions.** If `g` is `L`-Lipschitz on `[0, 1]`, its right
Riemann sum with `Q ≥ 1` equal panels is within `L / Q` of `∫₀¹ g`. -/
theorem aoo_norm_integral_sub_riemann_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - g s‖ ≤ L * |t - s|) {Q : ℕ}
    (hQ : 0 < Q) :
    ‖(∫ t in (0 : ℝ)..1, g t) -
      ∑ k ∈ Finset.range Q, (1 / (Q : ℝ)) • g (((k + 1 : ℕ) : ℝ) / Q)‖ ≤ L / Q := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set a : ℕ → ℝ := fun k ↦ (k : ℝ) / Q with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have haQ : a Q = 1 := by simp [ha, hQ'.ne']
  have hmono : ∀ k, a k ≤ a (k + 1) := fun k ↦ by
    simp only [ha]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hQ'.le
  have hstep : ∀ k, a (k + 1) - a k = 1 / Q := fun k ↦ by
    simp only [ha]
    push_cast
    ring
  have hamem : ∀ k ≤ Q, a k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨div_nonneg (Nat.cast_nonneg k) hQ'.le, by
      simp only [ha]
      rw [div_le_one hQ']
      exact_mod_cast hk⟩
  have hcont : ContinuousOn g (Icc 0 1) := by
    have hlip : LipschitzOnWith (Real.toNNReal L) g (Icc 0 1) :=
      LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ by
        rw [dist_eq_norm, Real.coe_toNNReal _ hL, Real.dist_eq]
        exact hg s hs t ht
    exact hlip.continuousOn
  have hsub : ∀ k < Q, Icc (a k) (a (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun k hk ↦
    Icc_subset_Icc (hamem k hk.le).1 (hamem (k + 1) hk).2
  have hint : ∀ k < Q, IntervalIntegrable g MeasureTheory.volume (a k) (a (k + 1)) :=
    fun k hk ↦ by
      refine ContinuousOn.intervalIntegrable (hcont.mono ?_)
      rw [uIcc_of_le (hmono k)]
      exact hsub k hk
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haQ] at hsum
  rw [← hsum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range Q,
      ‖(∫ x in a k..a (k + 1), g x) - (1 / (Q : ℝ)) • g (((k + 1 : ℕ) : ℝ) / Q)‖ ≤
        L / Q * (1 / Q) := by
    intro k hk
    have hk' : k < Q := Finset.mem_range.1 hk
    have hconst : (1 / (Q : ℝ)) • g (((k + 1 : ℕ) : ℝ) / Q) =
        ∫ _ in a k..a (k + 1), g (a (k + 1)) := by
      rw [intervalIntegral.integral_const, hstep]
    rw [hconst, ← intervalIntegral.integral_sub (hint k hk') intervalIntegrable_const]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (C := L / Q) (f := fun x ↦ g x - g (a (k + 1))) (fun x hx ↦ by
        rw [uIoc_of_le (hmono k)] at hx
        have hx1 : x ∈ Icc (0 : ℝ) 1 := hsub k hk' ⟨hx.1.le, hx.2⟩
        refine (hg _ (hamem (k + 1) hk') _ hx1).trans ?_
        rw [div_eq_mul_one_div L, abs_of_nonpos (by linarith [hx.2])]
        refine mul_le_mul_of_nonneg_left ?_ hL
        linarith [hstep k, hx.1])
    rwa [hstep, abs_of_nonneg (by positivity)] at hb
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- **Holomorphic radial integrals.** If `Ψ(z, t)` is holomorphic in `z` on the open set `U`
for every `t ∈ [0, 1]` and `L`-Lipschitz in `t ∈ [0, 1]` for every `z ∈ U`, then
`z ↦ ∫₀¹ Ψ(z, t) dt` is holomorphic on `U`. -/
theorem aoo_differentiableOn_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [SMulCommClass ℂ ℝ E] [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U)
    {Ψ : ℂ → ℝ → E} {L : ℝ} (hL : 0 ≤ L)
    (hΨ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z ↦ Ψ z t) U)
    (hlip : ∀ z ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Ψ z t - Ψ z s‖ ≤ L * |t - s|) :
    DifferentiableOn ℂ (fun z ↦ ∫ t in (0 : ℝ)..1, Ψ z t) U := by
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop)
    (F := fun (Q : ℕ) z ↦ ∑ k ∈ Finset.range (Q + 1),
      (1 / ((Q + 1 : ℕ) : ℝ)) • Ψ z (((k + 1 : ℕ) : ℝ) / ((Q + 1 : ℕ) : ℝ))) ?_ ?_ hU
  · refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun Q : ℕ ↦ L / ((Q + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat L).comp (tendsto_add_atTop_nat 1)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with Q hQ z hz
    rw [dist_eq_norm]
    exact (aoo_norm_integral_sub_riemann_le hL (hlip z hz) (Nat.succ_pos Q)).trans_lt hQ
  · refine Eventually.of_forall fun Q ↦ DifferentiableOn.fun_sum fun k hk ↦ ?_
    have hk' : k < Q + 1 := Finset.mem_range.1 hk
    have hmem : ((k + 1 : ℕ) : ℝ) / ((Q + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by
        rw [div_le_one (by positivity)]
        exact_mod_cast hk'⟩
    exact (hΨ _ hmem).const_smul _

end Ising3D
