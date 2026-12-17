/- Reading edition
Decomposes rectangle weights into disjoint geometric shells and sums shellwise integral
estimates to bound the truncated integral with an explicit discretization error.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MeasureTheory

theorem ExtendedGridPoint.measurable_set_cell (g : ExtendedGridPoint) (i : ℕ) : MeasurableSet (g.windowBand i) := measurableSet_Ioc

theorem ExtendedGridPoint.shell_endpoint_succ (g : ExtendedGridPoint) (i : ℕ) :
    g.β * Real.exp ((i + 1) * g.η) = g.β * Real.exp (i * g.η) * Real.exp g.η := by
  rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem ExtendedGridPoint.shells_disjoint (g : ExtendedGridPoint) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.windowBand i) (g.windowBand j) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)).symm
  rw [Set.disjoint_left]
  intro μ hMuMem hCoordBound
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hMuMem hCoordBound
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this g.eta_pos.le
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.beta_pos.le
  linarith [hMuMem.2, hCoordBound.1]

theorem RectangleRepresentation.smoothed_weight_of_mem_shell {g : ExtendedGridPoint} (S : RectangleRepresentation g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.windowBand i₀) :
    S.smoothedWeight μ = S.φ i₀ := by
  unfold RectangleRepresentation.smoothedWeight
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ hNonzero
    have : μ ∉ g.windowBand i := fun h => Set.disjoint_left.mp (g.shells_disjoint hNonzero) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem RectangleRepresentation.degree_integrand_of_mem_shell {g : ExtendedGridPoint} (S : RectangleRepresentation g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.windowBand i₀) :
    S.weightedIndicatorSum μ = S.f i₀ := by
  unfold RectangleRepresentation.weightedIndicatorSum
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ hNonzero
    have : μ ∉ g.windowBand i := fun h => Set.disjoint_left.mp (g.shells_disjoint hNonzero) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem RectangleRepresentation.smoothed_weight_eq_zero_off_shells {g : ExtendedGridPoint} (S : RectangleRepresentation g) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.windowBand i) :
    S.smoothedWeight μ = 0 := by
  unfold RectangleRepresentation.smoothedWeight
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem RectangleRepresentation.weighted_min_div_eq_sum_indicators {g : ExtendedGridPoint} (S : RectangleRepresentation g) (s μ : ℝ) :
    S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s / μ =
      ∑ i ∈ Finset.range g.K, (g.windowBand i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.windowBand i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [S.smoothed_weight_of_mem_shell hi₀ hμ, S.degree_integrand_of_mem_shell hi₀ hμ, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hμ]
    · intro i _ hNonzero
      have : μ ∉ g.windowBand i := fun h' => Set.disjoint_left.mp (g.shells_disjoint hNonzero) h' hμ
      simp [Set.indicator_apply, this]
    · intro h'; exact absurd (Finset.mem_range.mpr hi₀) h'
  · push_neg at h
    rw [S.smoothed_weight_eq_zero_off_shells h, zero_mul, zero_div]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem ExtendedGridPoint.exp_eta_bounds (g : ExtendedGridPoint) : Real.exp g.η - 1 ≤ 2 * g.η ∧ Real.exp g.η ≤ 4 / 3 := by
  have h := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos g.eta_pos]; linarith [g.etaLe2])
  rw [abs_of_pos g.eta_pos] at h
  have h1 := (le_abs_self _).trans h
  exact ⟨h1, by linarith [g.etaLe2]⟩

theorem RectangleRepresentation.integrable_on_cell_min_div {g : ExtendedGridPoint} (S : RectangleRepresentation g) (s : ℝ) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) (g.windowBand i) := by
  have hlo : 0 < g.β * Real.exp (i * g.η) := mul_pos g.beta_pos (Real.exp_pos _)
  have hc : ContinuousOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact (continuous_const.mul ((continuous_const.mul continuous_id).min continuous_const)).continuousOn
    · intro x hx; exact (lt_of_lt_of_le hlo hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem RectangleRepresentation.shell_integral_le {g : ExtendedGridPoint} (S : RectangleRepresentation g) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    ∫ μ in g.windowBand i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤
      g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s + 2 * g.η ^ 2 * s := by
  have hη := g.eta_pos
  obtain ⟨hGridProperty, -⟩ := g.exp_eta_bounds
  have hint := S.integrable_on_cell_min_div s i
  have hIntervalProperty := g.shell_endpoint_succ i
  set lo := g.β * Real.exp (i * g.η) with hLoDef
  have hlo : 0 < lo := mul_pos g.beta_pos (Real.exp_pos _)
  have hGridIntervalEq : g.windowBand i = Set.Ioc lo (lo * Real.exp g.η) := by rw [← hIntervalProperty]; rfl
  rw [hGridIntervalEq] at hint ⊢
  set m := min ((S.f i : ℝ) * lo) s with hValMul
  have hPhiNonneg : (0 : ℝ) ≤ S.φ i := NNReal.coe_nonneg _
  have hφ1 : (S.φ i : ℝ) ≤ 1 := by exact_mod_cast S.mono_le i
  have hfNonneg : (0 : ℝ) ≤ S.f i := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := le_min (mul_nonneg hfNonneg hlo.le) hs
  have hms : m ≤ s := min_le_right _ _
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have hIntegrandLe : ∀ μ ∈ Set.Ioc lo (lo * Real.exp g.η),
      (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤ ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by
    intro μ hμ
    have hμ0 : 0 < μ := hlo.trans hμ.1
    have h1 : min ((S.f i : ℝ) * μ) s ≤ Real.exp g.η * m := by
      rcases le_total ((S.f i : ℝ) * lo) s with h | h
      · rw [hValMul, min_eq_left h]
        calc min ((S.f i : ℝ) * μ) s ≤ (S.f i : ℝ) * μ := min_le_left _ _
          _ ≤ (S.f i : ℝ) * (lo * Real.exp g.η) := mul_le_mul_of_nonneg_left hμ.2 hfNonneg
          _ = Real.exp g.η * ((S.f i : ℝ) * lo) := by ring
      · rw [hValMul, min_eq_right h]
        calc min ((S.f i : ℝ) * μ) s ≤ s := min_le_right _ _
          _ ≤ Real.exp g.η * s := le_mul_of_one_le_left hs he1
    rw [div_eq_mul_inv]
    calc (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s * μ⁻¹ ≤ (S.φ i : ℝ) * (Real.exp g.η * m) * μ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hPhiNonneg) (inv_nonneg.mpr hμ0.le)
      _ = ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by ring
  have hUpperIntegrableOn : IntegrableOn (fun μ : ℝ => ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹)
      (Set.Ioc lo (lo * Real.exp g.η)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.mpr (hlo.trans_le hx.1).ne')
  have hle : lo ≤ lo * Real.exp g.η := le_mul_of_one_le_right hlo.le he1
  have key : (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (2 * g.η) := by
    have hA : (S.φ i : ℝ) * m ≤ s := by nlinarith
    calc (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (Real.exp g.η - 1) :=
          mul_le_mul_of_nonneg_right hA (by linarith)
      _ ≤ s * (2 * g.η) := mul_le_mul_of_nonneg_left hGridProperty hs
  calc ∫ μ in Set.Ioc lo (lo * Real.exp g.η), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
      ≤ ∫ μ in Set.Ioc lo (lo * Real.exp g.η), ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ :=
        setIntegral_mono_on hint hUpperIntegrableOn measurableSet_Ioc hIntegrandLe
    _ = ((S.φ i : ℝ) * Real.exp g.η * m) * g.η := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos hlo (hlo.trans_le hle), mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
    _ ≤ g.η * S.φ i * m + 2 * g.η ^ 2 * s := by
        nlinarith [mul_le_mul_of_nonneg_left key hη.le]

theorem RectangleRepresentation.tail_shell_integral_le {g : ExtendedGridPoint} (S : RectangleRepresentation g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) (i : ℕ) :
    ∫ μ in Set.Ioi (4 * hi / P), (g.windowBand i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ ≤
      (if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s else 0) + 2 * g.η ^ 2 * s := by
  have hη := g.eta_pos
  rw [integral_indicator (g.measurable_set_cell i), Measure.restrict_restrict (g.measurable_set_cell i)]
  have h2 : 0 ≤ 2 * g.η ^ 2 * s := by positivity
  split_ifs with h
  · calc ∫ μ in g.windowBand i ∩ Set.Ioi (4 * hi / P), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
        ≤ ∫ μ in g.windowBand i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ := by
          refine setIntegral_mono_set (S.integrable_on_cell_min_div s i) ?_ Set.inter_subset_left.eventuallyLE
          refine (ae_restrict_iff' (g.measurable_set_cell i)).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
          simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hμ
          have hμ0 : 0 < μ := (mul_pos g.beta_pos (Real.exp_pos _)).trans hμ.1
          exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _)
            (le_min (mul_nonneg (Nat.cast_nonneg _) hμ0.le) hs)) hμ0.le
      _ ≤ _ := S.shell_integral_le hs i
  · have hempty : g.windowBand i ∩ Set.Ioi (4 * hi / P) = ∅ := by
      ext μ
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hμ
      simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hμ
      rw [g.shell_endpoint_succ i] at hμ
      push_neg at h
      obtain ⟨-, he⟩ := g.exp_eta_bounds
      have h3 : 0 ≤ 3 * hi / P := div_nonneg (by linarith) (Nat.cast_nonneg _)
      have h4 := mul_lt_mul_of_pos_right h (Real.exp_pos g.η)
      have h5 := mul_le_mul_of_nonneg_left he h3
      have hMulFourThirdsEq : 3 * hi / P * (4 / 3) = 4 * hi / P := by ring
      linarith [hμ.2]
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    linarith

theorem RectangleRepresentation.tail_integral_sub_error_le {g : ExtendedGridPoint} (S : RectangleRepresentation g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) :
    (∫ μ in Set.Ioi (4 * hi / P), S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s / μ) - 2 * g.η * s * (g.K * g.η) ≤
      S.cappedRectangleSumAboveCutoff hi s P := by
  have hIntegrandEq : (fun μ => S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s / μ) = fun μ =>
      ∑ i ∈ Finset.range g.K, (g.windowBand i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ :=
    funext fun μ => S.weighted_min_div_eq_sum_indicators s μ
  rw [hIntegrandEq, integral_finset_sum _ (fun i _ =>
    ((S.integrable_on_cell_min_div s i).integrable_indicator (g.measurable_set_cell i)).integrableOn)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range g.K) => S.tail_shell_integral_le hs hP hhi i
  rw [sub_le_iff_le_add]
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, RectangleRepresentation.cappedRectangleSumAboveCutoff, Finset.sum_filter]
  ring

end ZeroEstimates
