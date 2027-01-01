import Ising.PaperII.Moments.Measures.Moments

/-!
# Stage ExAB: the layer-cake formula for moments and the bound by a Beta integral

Generic real analysis behind tex 661-666 of `cubic_ising_onsager.tex`: for a probability measure
`ν` carried by `[0,1]`,

* `exAB_layer_cake`: `M_n = n ∫_0^1 a^{n-1} ν([a,1]) da` for `n ≥ 1` ("integration of the
  distribution tail");
* `exAB_moment_le_beta`: if `ν([1-s,1]) ≤ 2√s` for `0 < s ≤ 1` (the tail estimate
  `ons:measure-tail`), then `M_n ≤ 2n ∫_0^1 a^{n-1} √(1-a) da`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Ising3D

/-- The tail function `a ↦ ν([a,1])` is antitone. -/
theorem exAB_tail_antitone (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Antitone fun a : ℝ ↦ ν.real (Set.Icc a 1) := fun _ _ hab ↦
  measureReal_mono (Set.Icc_subset_Icc_left hab)

/-- The tail function `a ↦ ν([a,1])` is measurable. -/
theorem exAB_tail_measurable (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measurable fun a : ℝ ↦ ν.real (Set.Icc a 1) :=
  (exAB_tail_antitone ν).measurable

/-- For a measure carried by `[0,1]`, the half-line `[a,∞)` has the measure of `[a,1]`. -/
theorem exAB_measure_Ici (ν : Measure ℝ) (hν : ν (Set.Icc 0 1)ᶜ = 0) (a : ℝ) :
    ν {t | a ≤ t} = ν (Set.Icc a 1) := by
  refine measure_congr ?_
  filter_upwards [exAB_ae_mem ν hν] with t ht
  exact ⟨fun h ↦ ⟨h, ht.2⟩, fun h ↦ h.1⟩

/-- The integrand `a ↦ a^m ν([a,1])` of the layer-cake formula is interval integrable. -/
theorem exAB_tail_intervalIntegrable (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ)
    (a b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ t ^ m * ν.real (Set.Icc t 1)) volume a b := by
  have hmono : IntervalIntegrable (fun t : ℝ ↦ ν.real (Set.Icc t 1)) volume a b :=
    (exAB_tail_antitone ν).intervalIntegrable
  exact hmono.continuousOn_mul (by fun_prop)

/-- **Layer-cake formula (tex 662-663).** For a probability measure carried by `[0,1]` and
`n ≥ 1`, `M_n = n ∫_0^1 a^{n-1} ν([a,1]) da`. -/
theorem exAB_layer_cake (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    exAB_moment ν n = n * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * ν.real (Set.Icc a 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hae := exAB_ae_mem ν hν
  have key := lintegral_comp_eq_lintegral_meas_le_mul ν (f := fun t : ℝ ↦ t)
    (g := fun t : ℝ ↦ ((m : ℝ) + 1) * t ^ m)
    (by filter_upwards [hae] with t ht using ht.1) aemeasurable_id
    (fun t _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ ((m : ℝ) + 1) * t ^ m).intervalIntegrable
      _ _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := ht
      positivity)
  have hL : ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..ω, ((m : ℝ) + 1) * t ^ m) ∂ν =
      ENNReal.ofReal (exAB_moment ν (m + 1)) := by
    rw [exAB_moment, ofReal_integral_eq_lintegral_ofReal (exAB_integrable_pow ν hν _)
      (by filter_upwards [hae] with t ht using pow_nonneg ht.1 _)]
    refine lintegral_congr fun ω ↦ ?_
    congr 1
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    simp
  have hint : IntegrableOn (fun t : ℝ ↦ ((m : ℝ) + 1) * (t ^ m * ν.real (Set.Icc t 1)))
      (Set.Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (exAB_tail_intervalIntegrable ν m 0 1)).const_mul _
  have hR : ∫⁻ t in Set.Ioi (0 : ℝ), ν {a | t ≤ a} * ENNReal.ofReal (((m : ℝ) + 1) * t ^ m) =
      ENNReal.ofReal (((m : ℝ) + 1) * ∫ a in (0 : ℝ)..1, a ^ m * ν.real (Set.Icc a 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal hint
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht0 : (0 : ℝ) < t := ht.1
          positivity),
      ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
    have hzero : ∫⁻ t in Set.Ioi (1 : ℝ),
        ν {a | t ≤ a} * ENNReal.ofReal (((m : ℝ) + 1) * t ^ m) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)]
      · simp
      · intro t ht
        have ht1 : (1 : ℝ) < t := ht
        beta_reduce
        rw [exAB_measure_Ici ν hν, Set.Icc_eq_empty (not_le.2 ht1)]
        simp
    rw [hzero, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hre : ((m : ℝ) + 1) * (t ^ m * ν.real (Set.Icc t 1)) =
        ν.real (Set.Icc t 1) * (((m : ℝ) + 1) * t ^ m) := by ring
    rw [exAB_measure_Ici ν hν, hre, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  rw [hL, hR, ENNReal.ofReal_eq_ofReal_iff (exAB_moment_nonneg ν hν _)] at key
  · rw [key]
    push_cast
    ring
  · refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one ?_)
    intro t ht
    exact mul_nonneg (pow_nonneg ht.1 _) measureReal_nonneg

/-- **Moment bound by the Beta integral (tex 664).** Let `ν` be a probability measure carried by
`[0,1]` with `ν([1-s,1]) ≤ 2√s` for all `0 < s ≤ 1` (the tail estimate `ons:measure-tail`,
tex 658-660; the minimum with `1` there is automatic). Then, for `n ≥ 1`,
`M_n ≤ 2n ∫_0^1 a^{n-1} √(1-a) da`. -/
theorem exAB_moment_le_beta (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (htail : ∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s)
    (n : ℕ) (hn : 1 ≤ n) :
    exAB_moment ν n ≤ 2 * (n : ℝ) * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) := by
  rw [exAB_layer_cake ν hν n hn, mul_assoc (2 : ℝ), mul_left_comm (2 : ℝ),
    ← intervalIntegral.integral_const_mul (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (exAB_tail_intervalIntegrable ν (n - 1) 0 1)
    ((by fun_prop : Continuous fun a : ℝ ↦ 2 * (a ^ (n - 1) * Real.sqrt (1 - a))).intervalIntegrable
      _ _) fun a ha ↦ ?_
  have h := htail (1 - a) (by linarith [ha.2]) (by linarith [ha.1])
  rw [sub_sub_cancel] at h
  calc a ^ (n - 1) * ν.real (Set.Icc a 1) ≤ a ^ (n - 1) * (2 * Real.sqrt (1 - a)) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg ha.1.le _)
    _ = 2 * (a ^ (n - 1) * Real.sqrt (1 - a)) := by ring

end Ising3D
