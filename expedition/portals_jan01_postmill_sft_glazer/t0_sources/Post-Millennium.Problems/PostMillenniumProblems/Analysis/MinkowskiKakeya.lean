/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Minkowski Dimension and the Planar Kakeya Neighbourhood Bridge (Problem 17)

Defines `lowerMinkowskiDim` for subsets of `Fin n → ℝ` via the Lebesgue measure of
`Metric.thickening δ K`, and proves the bridge `lowerMinkowskiDim_ge_two_of_log_bound`:
if `volume (Metric.thickening δ K) ≥ c / log (1 / δ)` as `δ → 0⁺`, then
`2 ≤ lowerMinkowskiDim 2 K`.
-/

namespace PostMillenniumProblems.Analysis

open scoped ENNReal NNReal
open MeasureTheory Filter Topology

/-- Lower Minkowski (box-counting) dimension of a bounded set `K ⊆ ℝ^n`, defined via
the Lebesgue volume of its `δ`-thickening `Metric.thickening δ K`. -/
noncomputable def lowerMinkowskiDimBounded (n : ℕ) (K : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨆ (d : ℝ≥0) (_ : ∃ c > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c * δ ^ ((n : ℝ) - d)) ≤ volume (Metric.thickening δ K)), (d : ℝ≥0∞)

/-- Lower Minkowski (box-counting) dimension of `K ⊆ ℝ^n`, defined as the supremum
over `R : ℕ` of `lowerMinkowskiDimBounded n (K ∩ Metric.ball 0 R)` so that it is
well-behaved on unbounded sets as well. -/
noncomputable def lowerMinkowskiDim (n : ℕ) (K : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨆ R : ℕ, lowerMinkowskiDimBounded n (K ∩ Metric.ball 0 R)

/-- **Logarithmic neighbourhood bridge:** if a bounded set `K ⊆ ℝ^2` has `δ`-thickening
of Lebesgue measure at least `c / log (1 / δ)` as `δ → 0⁺` (for some `c > 0`), then
`2 ≤ lowerMinkowskiDim 2 K`. -/
theorem lowerMinkowskiDim_ge_two_of_log_bound (K : Set (Fin 2 → ℝ))
    (hK_bdd : Bornology.IsBounded K)
    (hlog : ∃ c > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c / Real.log (1 / δ)) ≤ volume (Metric.thickening δ K)) :
    (2 : ℝ≥0∞) ≤ lowerMinkowskiDim 2 K := by
  obtain ⟨R₀, hR₀⟩ := hK_bdd.subset_ball 0
  obtain ⟨R, hR⟩ := exists_nat_gt R₀
  have hK_eq : K ∩ Metric.ball (0 : Fin 2 → ℝ) R = K :=
    Set.inter_eq_left.mpr (hR₀.trans (Metric.ball_subset_ball hR.le))
  refine le_trans ?_ (le_iSup (fun R : ℕ => lowerMinkowskiDimBounded 2 (K ∩ Metric.ball 0 R)) R)
  rw [hK_eq]
  obtain ⟨c, hc_pos, hc_ev⟩ := hlog
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  by_cases h2 : (2 : ℝ≥0∞) ≤ ε
  · exact h2.trans le_add_self
  · have h_lt : ∀ d : ℝ≥0, (d : ℝ) < 2 → (d : ℝ≥0∞) ≤ lowerMinkowskiDimBounded 2 K := by
      intro d hd
      have h_exp : 0 < (2 : ℝ) - d := sub_pos.mpr hd
      have h_o : Real.log =o[atTop] fun x : ℝ => x ^ ((2 : ℝ) - d) :=
        isLittleO_log_rpow_atTop h_exp
      have h_comp := h_o.comp_tendsto tendsto_inv_nhdsGT_zero
      have h_ev_lt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ^ ((2 : ℝ) - d) * Real.log (1 / δ) ≤ 1 := by
        filter_upwards [h_comp.bound zero_lt_one, self_mem_nhdsWithin] with δ hδ hδ_pos
        have hδ0 : 0 < δ := hδ_pos
        simp only [Function.comp_apply, Real.norm_eq_abs, one_mul] at hδ
        rw [Real.inv_rpow hδ0.le] at hδ
        have h1 : Real.log δ⁻¹ ≤ (δ ^ ((2 : ℝ) - d))⁻¹ :=
          (le_abs_self _).trans (hδ.trans (abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hδ0.le _))).le)
        rw [one_div]
        calc δ ^ ((2 : ℝ) - d) * Real.log δ⁻¹
            ≤ δ ^ ((2 : ℝ) - d) * (δ ^ ((2 : ℝ) - d))⁻¹ :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hδ0.le _)
          _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hδ0 _).ne'
      have h_ev_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal (c * δ ^ ((2 : ℝ) - d)) ≤ volume (Metric.thickening δ K) := by
        filter_upwards [hc_ev, h_ev_lt, self_mem_nhdsWithin,
          (tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop 1))] with δ hvol hlog1 hδ_pos hinv_gt
        have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by simpa [one_div] using hinv_gt)
        have h1 : δ ^ ((2 : ℝ) - d) ≤ 1 / Real.log (1 / δ) :=
          (le_div_iff₀ hlog_pos).mpr hlog1
        refine (ENNReal.ofReal_le_ofReal ?_).trans hvol
        calc c * δ ^ ((2 : ℝ) - d)
            ≤ c * (1 / Real.log (1 / δ)) := mul_le_mul_of_nonneg_left h1 hc_pos.le
          _ = c / Real.log (1 / δ) := mul_one_div c _
      exact le_iSup₂_of_le d ⟨c, hc_pos, h_ev_bound⟩ le_rfl
    let d : ℝ≥0 := ⟨max (2 - (ε : ℝ)) 0, le_max_right _ _⟩
    have hd_lt : (d : ℝ) < 2 := by
      change max (2 - (ε : ℝ)) 0 < 2
      have hε_pos : (0 : ℝ) < ε := hε
      exact max_lt (by linarith) (by norm_num)
    have hd_ge : (2 : ℝ≥0∞) ≤ (d : ℝ≥0∞) + ε := by
      norm_cast
      change (2 : ℝ) ≤ max (2 - (ε : ℝ)) 0 + ε
      linarith [le_max_left (2 - (ε : ℝ)) 0]
    exact hd_ge.trans (add_le_add (h_lt d hd_lt) le_rfl)

/-- Every subset of `ℝ^2` has lower Minkowski dimension at most `2`. -/
theorem lowerMinkowskiDim_le_two (K : Set (Fin 2 → ℝ)) :
    lowerMinkowskiDim 2 K ≤ 2 := by
  refine iSup_le fun R => iSup₂_le fun d ⟨c, hc_pos, hc_ev⟩ => ?_
  by_contra hd_gt
  have hd2 : (2 : ℝ) < d := by
    rw [not_le] at hd_gt
    exact_mod_cast hd_gt
  have h_neg : (2 : ℝ) - d < 0 := sub_neg.mpr hd2
  let V : ℝ≥0∞ := volume (Metric.ball (0 : Fin 2 → ℝ) (R + 1))
  have hV_lt_top : V < ⊤ := MeasureTheory.measure_ball_lt_top
  have h_vol_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c * δ ^ ((2 : ℝ) - d)) ≤ V := by
    filter_upwards [hc_ev, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ_vol hδ_Ioo
    refine hδ_vol.trans (measure_mono ?_)
    intro x hx
    rw [Metric.mem_thickening_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hy2 : dist y 0 < R := Metric.mem_ball.mp hy.2
    rw [Metric.mem_ball]
    calc dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
      _ < δ + R := add_lt_add hxy hy2
      _ < R + 1 := by linarith [hδ_Ioo.2]
  have h_tendsto : Tendsto (fun δ : ℝ => c * δ ^ ((2 : ℝ) - d)) (𝓝[>] 0) atTop := by
    have h_rpow : Tendsto (fun δ : ℝ => δ ^ ((2 : ℝ) - d)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun δ : ℝ => (δ⁻¹) ^ ((d : ℝ) - 2)) (𝓝[>] 0) atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hd2)).comp tendsto_inv_nhdsGT_zero
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le, neg_sub]
    exact Tendsto.const_mul_atTop hc_pos h_rpow
  have h_ev_gt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), V.toReal + 1 ≤ c * δ ^ ((2 : ℝ) - d) :=
    h_tendsto.eventually_ge_atTop (V.toReal + 1)
  obtain ⟨δ, hδ_le, hδ_gt⟩ := (h_vol_le.and h_ev_gt).exists
  have h_le_real : c * δ ^ ((2 : ℝ) - d) ≤ V.toReal :=
    ENNReal.ofReal_le_iff_le_toReal hV_lt_top.ne |>.mp hδ_le
  linarith

/-- If a bounded set `K ⊆ ℝ^2` satisfies the logarithmic thickening bound
`volume (Metric.thickening δ K) ≥ c / log (1 / δ)` as `δ → 0⁺`, then
`lowerMinkowskiDim 2 K = 2`. -/
theorem lowerMinkowskiDim_eq_two_of_log_bound (K : Set (Fin 2 → ℝ))
    (hK_bdd : Bornology.IsBounded K)
    (hlog : ∃ c > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c / Real.log (1 / δ)) ≤ volume (Metric.thickening δ K)) :
    lowerMinkowskiDim 2 K = 2 :=
  le_antisymm (lowerMinkowskiDim_le_two K) (lowerMinkowskiDim_ge_two_of_log_bound K hK_bdd hlog)

end PostMillenniumProblems.Analysis
