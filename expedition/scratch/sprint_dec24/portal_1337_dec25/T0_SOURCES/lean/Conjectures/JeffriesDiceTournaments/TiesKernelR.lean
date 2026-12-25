import Conjectures.JeffriesDiceTournaments.TiesSigma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open Filter Topology Set MeasureTheory intervalIntegral

namespace JeffriesDiceTournaments.Ties

/-- Real kernel on the real line: `2 e^{(1-β)t} / (e^t - 1)`. -/
noncomputable def kbR (β t : ℝ) : ℝ := 2 * Real.exp ((1 - β) * t) / (Real.exp t - 1)

/-- The symmetrized kernel `kbR t + kbR (-t)`. -/
noncomputable def jjR (β t : ℝ) : ℝ := kbR β t + kbR β (-t)

theorem exp_sub_one_ne {t : ℝ} (ht : t ≠ 0) : Real.exp t - 1 ≠ 0 := by
  intro h
  have : Real.exp t = Real.exp 0 := by rw [Real.exp_zero]; linarith
  exact ht (Real.exp_injective this)

theorem jjR_eq {β t : ℝ} (ht : t ≠ 0) :
    jjR β t = 2 * (Real.exp ((1 - β) * t) - Real.exp (β * t)) / (Real.exp t - 1) := by
  unfold jjR kbR
  have h1 := exp_sub_one_ne ht
  have h2 : Real.exp (-t) - 1 ≠ 0 := exp_sub_one_ne (neg_ne_zero.mpr ht)
  have e1 : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have e2 : Real.exp ((1 - β) * (-t)) = Real.exp (β * t) / Real.exp t := by
    rw [show (1 - β) * (-t) = β * t - t by ring, Real.exp_sub]
  have e3 : Real.exp ((1 - β) * t) * Real.exp (β * t) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [e2, e1]
  have h3 : (Real.exp t)⁻¹ - 1 = -(Real.exp t - 1) / Real.exp t := by field_simp; ring
  rw [h3]
  field_simp
  ring

theorem jjR_pos {β t : ℝ} (hβ : β < 1 / 2) (ht : 0 < t) : 0 < jjR β t := by
  rw [jjR_eq ht.ne']
  have h1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  have h2 : Real.exp (β * t) < Real.exp ((1 - β) * t) := Real.exp_lt_exp.mpr (by nlinarith)
  positivity

theorem jjR_neg {β t : ℝ} (hβ : 1 / 2 < β) (ht : 0 < t) : jjR β t < 0 := by
  rw [jjR_eq ht.ne']
  have h1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  have h2 : Real.exp ((1 - β) * t) < Real.exp (β * t) := Real.exp_lt_exp.mpr (by nlinarith)
  apply div_neg_of_neg_of_pos _ h1
  linarith

theorem jjR_bound {β t : ℝ} (h0 : 0 < β) (h1 : β < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |jjR β t| ≤ 4 * Real.exp 1 := by
  rw [jjR_eq ht0.ne']
  have hd : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hdpos : 0 < Real.exp t - 1 := lt_of_lt_of_le ht0 hd
  have hx : |(1 - 2 * β) * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos ht0]
    have : |1 - 2 * β| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |1 - 2 * β| * t ≤ 1 * 1 := mul_le_mul this ht1 ht0.le zero_le_one
      _ = 1 := one_mul 1
  have hexp := Real.abs_exp_sub_one_le hx
  have hnum : Real.exp ((1 - β) * t) - Real.exp (β * t) =
      Real.exp (β * t) * (Real.exp ((1 - 2 * β) * t) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [hnum, abs_div, abs_mul, abs_mul, abs_of_pos hdpos, abs_two, abs_of_pos (Real.exp_pos _)]
  have hb : Real.exp (β * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith)
  have habs : |1 - 2 * β| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hxa : |Real.exp ((1 - 2 * β) * t) - 1| ≤ 2 * t := by
    refine hexp.trans ?_
    rw [abs_mul, abs_of_pos ht0] at *
    nlinarith [abs_nonneg (1 - 2 * β)]
  rw [div_le_iff₀ hdpos]
  have : 2 * (Real.exp (β * t) * |Real.exp ((1 - 2 * β) * t) - 1|) ≤
      2 * (Real.exp 1 * (2 * t)) :=
    by gcongr
  calc _ ≤ 2 * (Real.exp 1 * (2 * t)) := this
    _ = 4 * Real.exp 1 * t := by ring
    _ ≤ 4 * Real.exp 1 * (Real.exp t - 1) := by gcongr

theorem continuousAt_kbR (β : ℝ) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (kbR β) t := by
  unfold kbR
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.div
    (Real.continuous_exp.sub continuous_const).continuousAt (exp_sub_one_ne ht)

theorem continuousAt_jjR (β : ℝ) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (jjR β) t := by
  unfold jjR
  exact (continuousAt_kbR β ht).add
    ((continuousAt_kbR β (neg_ne_zero.mpr ht)).comp (continuous_neg.continuousAt))

theorem measurable_jjR (β : ℝ) : Measurable (jjR β) := by
  unfold jjR kbR
  fun_prop

theorem jjR_intervalIntegrable {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (jjR β) volume 0 u := by
  have hA : IntervalIntegrable (jjR β) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := 4 * Real.exp 1) (by simp)
      (measurable_jjR β).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs]; exact jjR_bound h0 h1 ht.1 ht.2
  have hB : ∀ M : ℝ, 1 ≤ M → IntervalIntegrable (jjR β) volume 1 M := by
    intro M hM
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hM] at ht
    exact (continuousAt_jjR β (by linarith [ht.1])).continuousWithinAt
  by_cases hu1 : u ≤ 1
  · exact hA.mono_set (by rw [uIcc_of_le hu, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hu1)
  · push Not at hu1
    exact hA.trans (hB u hu1.le)

/-- Primitive of the symmetrized kernel from `0`. -/
noncomputable def Jf (β u : ℝ) : ℝ := ∫ t in (0:ℝ)..u, jjR β t

theorem Jf_hasDerivAt {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (Jf β) (jjR β u) u := by
  unfold Jf
  refine intervalIntegral.integral_hasDerivAt_right
    (jjR_intervalIntegrable h0 h1 hu.le) ?_ (continuousAt_jjR β hu.ne')
  exact (measurable_jjR β).stronglyMeasurable.stronglyMeasurableAtFilter

theorem Jf_small {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Jf β u| ≤ 4 * Real.exp 1 * u := by
  unfold Jf
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
    (f := jjR β) (C := 4 * Real.exp 1) (fun t ht => by
      rw [uIoc_of_le hu0] at ht
      rw [Real.norm_eq_abs]; exact jjR_bound h0 h1 ht.1 (ht.2.trans hu1))
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ u - 0)] at this
  simpa [mul_comm] using this

theorem Jf_tendsto_zero {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    Tendsto (Jf β) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < 4 * Real.exp 1 := by positivity
  have : ∀ᶠ u in 𝓝[>] (0:ℝ), u < min 1 (ε / (4 * Real.exp 1)) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_min one_pos (by positivity)))
  filter_upwards [this, self_mem_nhdsWithin] with u hu hu0
  have hu0' : 0 < u := hu0
  have hu1 : u < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : u < ε / (4 * Real.exp 1) := lt_of_lt_of_le hu (min_le_right _ _)
  rw [Real.dist_eq, sub_zero]
  calc |Jf β u| ≤ 4 * Real.exp 1 * u := Jf_small h0 h1 hu0'.le hu1.le
    _ < ε := by rwa [lt_div_iff₀ hC, mul_comm] at hu2

theorem Jf_mono_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (hβ : β < 1 / 2) {u : ℝ} (hu : 1 ≤ u) :
    Jf β 1 ≤ Jf β u := by
  unfold Jf
  have hI := jjR_intervalIntegrable h0 h1 (zero_le_one.trans hu)
  have hA : IntervalIntegrable (jjR β) volume 0 1 := jjR_intervalIntegrable h0 h1 zero_le_one
  have hB : IntervalIntegrable (jjR β) volume 1 u := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hu] at ht
    exact (continuousAt_jjR β (by linarith [ht.1])).continuousWithinAt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hA hB
  have : 0 ≤ ∫ t in (1:ℝ)..u, jjR β t := by
    apply intervalIntegral.integral_nonneg hu
    intro t ht
    exact (jjR_pos hβ (by linarith [ht.1])).le
  linarith

theorem Jf_one_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (hβ : β < 1 / 2) : 0 < Jf β 1 := by
  unfold Jf
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (jjR_intervalIntegrable h0 h1 zero_le_one)
  · intro t ht; exact jjR_pos hβ ht.1
  · exact zero_lt_one

end JeffriesDiceTournaments.Ties
