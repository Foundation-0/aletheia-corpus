/- Reading edition
Approximates a continuous admissible weight on an open subset of (2,p/2) by step functions
on separated geometric windows starting at 2, proving pointwise and L² convergence under
the logarithmic measure.
-/

module
public import P.PrimeCoordinates.W.WindowGeneratorConeAndGramFormulasPart2
public import P.Auxiliary.G.GeometricLadderOfScaleCentresPart2
import P.PrimeCoordinates.L.LogCircleMeasureUniqueness

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.ProjectionDecomposition
open PrimeCoordinates hiding projectiveRatio
open GrowthScaleModels.ScaleAssembly

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance instIsFiniteMeasureLogMeasure : IsFiniteMeasure (logMeasure p) := by
  refine isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  exact setLIntegral_mono' measurableSet_Ico fun μ hμ =>
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)

theorem log_measure_compl_Ico_eq_zero : logMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ico)

theorem ae_not_mem_countable {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂logMeasure p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (hs.ae_notMem _))

theorem lo_lt_hi2 (hη : 0 < η) (hl : 0 < l) : lo η l < upperWindow η l := by
  unfold lo upperWindow; nlinarith

theorem window_bounds_of_subset (hη : 0 < η) (hl : 0 < l) (h : joinShiftedUnit η l ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    2 ≤ lo η l ∧ upperWindow η l ≤ p / 2 :=
  (Set.Ioo_subset_Ioo_iff (lo_lt_hi2 hη hl)).1 h

theorem window_parameters_of_bounds (hp : 7 ≤ p) (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) (hl : 0 < l)
    (h : 2 ≤ lo η l ∧ upperWindow η l ≤ p / 2) : WindowParameterBounds p η l := by
  unfold lo upperWindow at h
  exact ⟨hp, hη, hEtaLtQuarter, by nlinarith [h.1], by nlinarith [h.2]⟩

theorem window_sum_apply_of_mem {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l')
    (c : ℝ → ℝ≥0) (hl : l ∈ Λ) (hμ : μ ∈ joinShiftedUnit η l) : (∑ l ∈ Λ, c l • windowIndicator η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl]
  · simp [windowIndicator, hμ]
  intro l' hl' ne
  have out : μ ∉ joinShiftedUnit η l' := fun h => by
    rcases ne.lt_or_gt with lt | lt
    · linarith [hd l' hl' l hl lt, hμ.1, h.2]
    · linarith [hd l hl l' hl' lt, hμ.2, h.1]
  simp [windowIndicator, out]

theorem window_sum_apply_of_not_mem {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ joinShiftedUnit η l) :
    (∑ l ∈ Λ, c l • windowIndicator η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [windowIndicator, hμ l hl]

def stepCount (p : ℕ) (η : ℝ) : ℕ := ⌈p / (scaleRatio η - 1)⌉₊
open Classical in
def gradedFamily (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (stepCount p η)).image (gridPoint2 1 η 2)).filter fun l => joinShiftedUnit η l ⊆ U
def windowApprox (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 :=
  ∑ l ∈ gradedFamily p U η, g (lo η l) • windowIndicator η l

open Classical in
theorem window_subset_of_mem_centers (hl : l ∈ gradedFamily p U η) : joinShiftedUnit η l ⊆ U := (Finset.mem_filter.1 hl).2

open Classical in
theorem exists_grid_index_of_mem (hl : l ∈ gradedFamily p U η) : ∃ k, gridPoint2 1 η 2 k = l := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, hk⟩

theorem window_approx_eq_zero_outside (hμ : μ ∉ U) : windowApprox p U η g μ = 0 :=
  window_sum_apply_of_not_mem (fun l => g (lo η l)) fun _ hl h => hμ (window_subset_of_mem_centers hl h)

section GridBounded
variable (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4)
include hη hEtaLtQuarter

theorem interior_center_pos (hl : l ∈ gradedFamily p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := exists_grid_index_of_mem hl
  have := pow_pos (zero_lt_one.trans (ratio_bounds hη hEtaLtQuarter).1) k
  exact div_pos (by linarith) (by linarith)

theorem interior_windows_separated : ∀ l ∈ gradedFamily p U η, ∀ l' ∈ gradedFamily p U η, l < l' → upperWindow η l ≤ lo η l' := by
  intro l hl l' hl' lt
  obtain ⟨k, rfl⟩ := exists_grid_index_of_mem hl
  obtain ⟨k', rfl⟩ := exists_grid_index_of_mem hl'
  rw [upper_centre, lo_centre hEtaLtQuarter]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ratio_bounds hη hEtaLtQuarter).1.le ?_) (by norm_num)
  exact (centre_strict_mono (θ := 1) (by norm_num) hη hEtaLtQuarter two_pos).lt_iff_lt.1 lt

theorem interior_windows_admissible (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    DigitCombination.SeparatedWindows p η (gradedFamily p U η) :=
  ⟨fun _ hl => window_parameters_of_bounds hp hη hEtaLtQuarter (interior_center_pos hη hEtaLtQuarter hl)
    (window_bounds_of_subset hη (interior_center_pos hη hEtaLtQuarter hl) ((window_subset_of_mem_centers hl).trans hU)), interior_windows_separated hη hEtaLtQuarter⟩

theorem le_ratio_pow_window_count : (p : ℝ) ≤ scaleRatio η ^ stepCount p η := by
  have r := (ratio_bounds hη hEtaLtQuarter).1
  have hn := (div_le_iff₀ (sub_pos.2 r)).1 (Nat.le_ceil ((p : ℝ) / (scaleRatio η - 1)))
  have hb := one_add_mul_le_pow (a := scaleRatio η - 1) (by linarith) (stepCount p η)
  rw [add_sub_cancel] at hb
  unfold stepCount at hb ⊢
  linarith

theorem window_approx_eq_nearby_value (hμ : μ ∈ Set.Ioo 2 (p / 2 : ℝ)) (off : ∀ k : ℕ, μ ≠ 2 * scaleRatio η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ windowApprox p U η g μ = g x := by
  obtain ⟨r1, r2, -⟩ := ratio_bounds hη hEtaLtQuarter
  obtain ⟨k, hkLower, hkUpper⟩ := exists_nat_pow_near (x := μ / 2) (by linarith [hμ.1]) r1
  have below : 2 * scaleRatio η ^ k < μ := lt_of_le_of_ne (by linarith) (off k).symm
  have len : 1 * 2 * scaleRatio η ^ (k + 1) - 1 * 2 * scaleRatio η ^ k ≤ η * μ := by
    rw [pow_succ]; nlinarith [pow_pos (zero_lt_one.trans r1) k]
  have mem : μ ∈ joinShiftedUnit η (gridPoint2 1 η 2 k) := by
    rw [joinShiftedUnit, lo_centre hEtaLtQuarter, upper_centre]; exact ⟨by linarith, by linarith⟩
  have sub : joinShiftedUnit η (gridPoint2 1 η 2 k) ⊆ U := fun x hx => by
    rw [joinShiftedUnit, lo_centre hEtaLtQuarter, upper_centre] at hx
    refine ball (Metric.mem_closedBall.2 ?_)
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hKLtCutoff : k < stepCount p η := by
    by_contra h
    linarith [pow_le_pow_right₀ r1.le (not_lt.1 h), le_ratio_pow_window_count hη hEtaLtQuarter (p := p), hμ.2,
      (p.cast_nonneg : (0 : ℝ) ≤ p)]
  refine ⟨lo η (gridPoint2 1 η 2 k), ?_,
    window_sum_apply_of_mem (interior_windows_separated hη hEtaLtQuarter) (fun l => g (lo η l)) ?_ mem⟩
  · rw [lo_centre hEtaLtQuarter, Real.dist_eq, abs_le]; constructor <;> linarith
  · classical exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 hKLtCutoff, rfl⟩, sub⟩

theorem combined_span_mono (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C)
    (μ : ℝ) : windowApprox p U η g μ ≤ C := by
  by_cases h : ∃ l ∈ gradedFamily p U η, μ ∈ joinShiftedUnit η l
  · obtain ⟨l, hl, hμ⟩ := h
    have e := window_bounds_of_subset hη (interior_center_pos hη hEtaLtQuarter hl) ((window_subset_of_mem_centers hl).trans hU)
    have hLoSpec := lo_lt_hi2 hη (interior_center_pos hη hEtaLtQuarter hl)
    exact (show windowApprox p U η g μ = g (lo η l) from
      window_sum_apply_of_mem (interior_windows_separated hη hEtaLtQuarter) _ hl hμ).trans_le (hC _ ⟨by linarith, by linarith⟩)
  · simp only [not_exists, not_and] at h
    exact (show windowApprox p U η g μ = 0 from window_sum_apply_of_not_mem _ h).trans_le zero_le

end GridBounded

def clippedFloor (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem mesh_pos (n : ℕ) : 0 < clippedFloor n := by unfold clippedFloor; positivity

theorem mesh_lt_quarter (n : ℕ) : clippedFloor n < 1 / 4 := by
  have : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  unfold clippedFloor; linarith

theorem tendsto_mesh_zero : Tendsto clippedFloor atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / 5) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (5 : ℝ)

theorem tendsto_indicator_of_off_grid (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ 2 * scaleRatio (clippedFloor n) ^ k) :
    Tendsto (fun n => windowApprox p U (clippedFloor n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμU : μ ∈ U
  swap
  · simp only [Set.indicator_of_notMem hμU, window_approx_eq_zero_outside hμU]; exact tendsto_const_nhds
  rw [Set.indicator_of_mem hμU, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU μ hμU
  obtain ⟨δ, hδ, hDeltaControl⟩ := Metric.continuous_iff.1 hg μ ε hε
  have small : Tendsto (fun n => clippedFloor n * μ) atTop (𝓝 0) := by
    simpa using tendsto_mesh_zero.mul_const μ
  filter_upwards [small.eventually (gt_mem_nhds (lt_min hδ hr))] with n hn
  obtain ⟨x, hx, he⟩ := window_approx_eq_nearby_value (g := g) (mesh_pos n) (mesh_lt_quarter n) (hU' hμU) (off n)
    ((Metric.closedBall_subset_ball (hn.trans_le (min_le_right _ _))).trans hball)
  rw [he]; exact hDeltaControl x (hx.trans_lt (hn.trans_le (min_le_left _ _)))

variable [Fact p.Prime]
theorem window_approx_admissible : isAdmissibleWeight p (windowApprox p U η g) :=
  Finset.sum_induction _ (isAdmissibleWeight p) (fun _ _ h h' => h.add h') (isAdmissibleWeight.const 0)
    fun l _ => (window_indicator_admissible η l).smul _

theorem tendsto_scaled_step_integral (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : isAdmissibleWeight p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - windowApprox p U (clippedFloor n) g μ : ℝ) ^ 2 ∂logMeasure p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have ha : ∀ μ, U.indicator g μ ≤ C := fun μ => Set.indicator_apply_le'
    (fun h => hC' μ ⟨by linarith [(hU' h).1], by linarith [(hU' h).1, (hU' h).2]⟩) fun _ => zero_le
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂logMeasure p) by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ) ^ 2) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun μ => ?_) ?_
  · exact (((hg.measurable.indicator hU.measurableSet).coe_nnreal_real.sub
      (window_approx_admissible (p := p)).1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · have a := NNReal.coe_le_coe.2 (ha μ)
    have b := NNReal.coe_le_coe.2 (combined_span_mono (mesh_pos n) (mesh_lt_quarter n) hU' hC' μ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [NNReal.coe_nonneg (U.indicator g μ)])
      (by linarith [NNReal.coe_nonneg (windowApprox p U (clippedFloor n) g μ)])
  · filter_upwards [ae_not_mem_countable (p := p)
      (Set.countable_range fun q : ℕ × ℕ => 2 * scaleRatio (clippedFloor q.1) ^ q.2)] with μ hμ
    have t := NNReal.tendsto_coe.2 (tendsto_indicator_of_off_grid hU hU' hg fun n k h => hμ ⟨(n, k), h.symm⟩)
    simpa using ((tendsto_const_nhds (x := ((U.indicator g μ : ℝ≥0) : ℝ))).sub t).pow 2

theorem exists_cellDecomposition (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ))
    (hg : Continuous g) (hg' : isAdmissibleWeight p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ DigitCombination.SeparatedWindows p η Λ ∧ (∀ l ∈ Λ, joinShiftedUnit η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) μ : ℝ) ^ 2 ∂logMeasure p < ε := by
  obtain ⟨n, h1, h2⟩ := ((tendsto_mesh_zero.eventually (gt_mem_nhds hε)).and
    ((tendsto_scaled_step_integral hU hU' hg hg').eventually (gt_mem_nhds hε))).exists
  exact ⟨clippedFloor n, _, h1, interior_windows_admissible (mesh_pos n) (mesh_lt_quarter n) hp hU', fun _ => window_subset_of_mem_centers, h2⟩

end AuxiliaryTheory.CoordinateModels.ProjectionDecomposition
