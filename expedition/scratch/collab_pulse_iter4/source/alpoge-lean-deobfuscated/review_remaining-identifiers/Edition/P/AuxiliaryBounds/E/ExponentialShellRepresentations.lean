/- Reading edition
Develops exponential shells (β e^{iη}, β e^{(i+1)η}]. It proves uniqueness, shifting and
coverage, then derives measurability, nonnegativity and integrability of weights, which
feed a combined entropy lower bound for rectangle towers.
-/

module
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
public import P.ZeroEstimates.Q.QuarticKernelDepthLowerBounds
public import P.ZeroEstimates.M.MonotoneLogIntegralTruncationBound
public import P.AuxiliaryBounds.G.GeometricShellIntegralBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

namespace ZeroEstimates
open AuxiliaryTheory MeasureTheory

private theorem mem_cells_unique {g : ExtendedGridPoint} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.windowBand i) (hj : μ ∈ g.windowBand j) :
    i = j := by
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, g.β * Real.exp (a * g.η) < μ → μ ≤ g.β * Real.exp ((b + 1) * g.η) → a < b + 1 := by
    intro a b h1 h2
    have h3 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) :=
      lt_of_mul_lt_mul_left (h1.trans_le h2) g.beta_pos.le
    rw [Real.exp_lt_exp] at h3
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.eta_pos.le
    exact_mod_cast h4
  have := key i j hi.1 hj.2
  have := key j i hj.1 hi.2
  omega

private theorem shell_gt_base {g : ExtendedGridPoint} {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.windowBand i) : g.β < μ := by
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hμ
  calc g.β ≤ g.β * Real.exp (i * g.η) :=
        le_mul_of_one_le_right g.beta_pos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.eta_pos.le))
    _ < μ := hμ.1

private theorem shell_subset_range {g : ExtendedGridPoint} {i : ℕ} (hi : i < g.K) :
    g.windowBand i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  intro μ hμ
  refine ⟨shell_gt_base hμ, ?_⟩
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hμ
  have hILtK : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
  exact hμ.2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hILtK g.eta_pos.le)) g.beta_pos.le)

private theorem exists_shell_of_between (g : ExtendedGridPoint) {a b : ℕ} {μ : ℝ} (h1 : g.β * Real.exp (a * g.η) < μ)
    (h2 : μ ≤ g.β * Real.exp (b * g.η)) : ∃ i, a ≤ i ∧ i < b ∧ μ ∈ g.windowBand i := by
  have hβ := g.beta_pos
  have hη := g.eta_pos
  have hμ : 0 < μ := lt_of_le_of_lt (by positivity) h1
  set x := Real.log (μ / g.β) / g.η with hx
  have hMuEqBetaExp : μ = g.β * Real.exp (x * g.η) := by
    rw [hx, div_mul_cancel₀ _ hη.ne', Real.exp_log (div_pos hμ hβ)]
    field_simp
  have hax : (a : ℝ) < x := by
    rw [hMuEqBetaExp] at h1
    have := lt_of_mul_lt_mul_left h1 hβ.le
    rw [Real.exp_lt_exp] at this
    exact lt_of_mul_lt_mul_right this hη.le
  have hxb : x ≤ b := by
    rw [hMuEqBetaExp] at h2
    have := le_of_mul_le_mul_left h2 hβ
    rw [Real.exp_le_exp] at this
    exact le_of_mul_le_mul_right this hη
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hax.le
  have hc1 : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hax
  have hcb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hxb
  have hcx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hxc : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  refine ⟨⌈x⌉₊ - 1, by omega, by omega, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = ⌈x⌉₊ - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc, hcast]
  rw [hMuEqBetaExp]
  constructor
  · apply mul_lt_mul_of_pos_left _ hβ
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (by linarith) hη
  · apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le

private theorem shell_shift {g : ExtendedGridPoint} {i : ℕ} (L : ℕ) {μ : ℝ} (hμ : μ ∈ g.windowBand i) :
    Real.exp (L * g.η) * μ ∈ g.windowBand (i + L) := by
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hμ ⊢
  have he : 0 < Real.exp (L * g.η) := Real.exp_pos _
  push_cast
  constructor
  · calc g.β * Real.exp ((i + L) * g.η) = Real.exp (L * g.η) * (g.β * Real.exp (i * g.η)) := by
          rw [add_mul, Real.exp_add]; ring
      _ < Real.exp (L * g.η) * μ := mul_lt_mul_of_pos_left hμ.1 he
  · calc Real.exp (L * g.η) * μ ≤ Real.exp (L * g.η) * (g.β * Real.exp ((i + 1) * g.η)) :=
          mul_le_mul_of_nonneg_left hμ.2 he.le
      _ = g.β * Real.exp ((i + L + 1) * g.η) := by
          rw [show ((i : ℝ) + L + 1) * g.η = L * g.η + (i + 1) * g.η by ring, Real.exp_add]; ring

private theorem sum_shell_indicator_eq (g : ExtendedGridPoint) (c : ℕ → ℝ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.windowBand i) :
    ∑ j ∈ Finset.range g.K, c j * (g.windowBand j).indicator 1 μ = c i := by
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ g.windowBand j := fun h => hj (mem_cells_unique h hμ)
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

private theorem sum_shell_indicator_outside (g : ExtendedGridPoint) (c : ℕ → ℝ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.windowBand i) :
    ∑ j ∈ Finset.range g.K, c j * (g.windowBand j).indicator 1 μ = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [Set.indicator_of_notMem (hμ j (Finset.mem_range.mp hj))]

private theorem RectangleRepresentation.degreeIntegrand_on_shell {g : ExtendedGridPoint} (S : RectangleRepresentation g) {i : ℕ} (hi : i < g.K) {μ : ℝ}
    (hμ : μ ∈ g.windowBand i) : S.weightedIndicatorSum μ = S.f i := by
  unfold RectangleRepresentation.weightedIndicatorSum
  exact sum_shell_indicator_eq g (fun j => (S.f j : ℝ)) hi hμ

private theorem RectangleRepresentation.degreeIntegrand_outside {g : ExtendedGridPoint} (S : RectangleRepresentation g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.windowBand i) :
    S.weightedIndicatorSum μ = 0 := by
  unfold RectangleRepresentation.weightedIndicatorSum
  exact sum_shell_indicator_outside g (fun j => (S.f j : ℝ)) hμ

private theorem RectangleRepresentation.smoothedWeight_outside {g : ExtendedGridPoint} (S : RectangleRepresentation g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.windowBand i) :
    S.smoothedWeight μ = 0 := by
  unfold RectangleRepresentation.smoothedWeight
  exact sum_shell_indicator_outside g (fun j => (S.φ j : ℝ)) hμ

private theorem RectangleRepresentation.degreeIntegrand_nonneg {g : ExtendedGridPoint} (S : RectangleRepresentation g) (μ : ℝ) : 0 ≤ S.weightedIndicatorSum μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem RectangleRepresentation.smoothedWeight_mem_unit {g : ExtendedGridPoint} (S : RectangleRepresentation g) (μ : ℝ) : 0 ≤ S.smoothedWeight μ ∧ S.smoothedWeight μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.windowBand i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.smoothed_weight_of_mem_shell hi hμ]
    exact ⟨NNReal.coe_nonneg _, by exact_mod_cast S.mono_le i⟩
  · push Not at h
    rw [S.smoothedWeight_outside h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem RectangleRepresentation.measurable_degreeIntegrand {g : ExtendedGridPoint} (S : RectangleRepresentation g) : Measurable S.weightedIndicatorSum := by
  unfold RectangleRepresentation.weightedIndicatorSum
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem RectangleRepresentation.measurable_smoothedWeight {g : ExtendedGridPoint} (S : RectangleRepresentation g) : Measurable S.smoothedWeight := by
  unfold RectangleRepresentation.smoothedWeight
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem RectangleRepresentation.smoothedWeight_mul_min {g : ExtendedGridPoint} (S : RectangleRepresentation g) (hφ : ∀ i, S.φ i = 1) {s : ℝ} (hs : 0 ≤ s)
    (μ : ℝ) : S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s = min (S.weightedIndicatorSum μ * μ) s := by
  by_cases h : ∃ i < g.K, μ ∈ g.windowBand i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.smoothed_weight_of_mem_shell hi hμ, hφ i]
    simp
  · push Not at h
    rw [S.smoothedWeight_outside h, S.degreeIntegrand_outside h]
    simp [min_eq_left hs]

private theorem RectangleRepresentation.integrableOn_weighted_min_div {g : ExtendedGridPoint} (S : RectangleRepresentation g) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    IntegrableOn (fun μ => S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s / μ) (Set.Ioi c) := by
  have hmeas : Measurable (fun μ => S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s / μ) :=
    (S.measurable_smoothedWeight.mul ((S.measurable_degreeIntegrand.mul measurable_id).min measurable_const)).div measurable_id
  have hind : (fun μ => S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s / μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator
        (fun μ => S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s / μ) := by
    funext μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      have : ∀ i < g.K, μ ∉ g.windowBand i := fun i hi h => hμ (shell_subset_range hi h)
      rw [S.smoothedWeight_outside this, zero_mul, zero_div]
  have hon : IntegrableOn (fun μ => S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s / μ)
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
    refine Measure.integrableOn_of_bounded (M := s / g.β) measure_Ioc_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
    have hμ0 : 0 < μ := g.beta_pos.trans hμ.1
    obtain ⟨h0, h1⟩ := S.smoothedWeight_mem_unit μ
    have hm0 : 0 ≤ min (S.weightedIndicatorSum μ * μ) s := le_min (mul_nonneg (S.degreeIntegrand_nonneg μ) hμ0.le) hs
    have hm1 : min (S.weightedIndicatorSum μ * μ) s ≤ s := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg h0 hm0) hμ0.le)]
    calc S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s / μ ≤ s / μ := by
          apply div_le_div_of_nonneg_right _ hμ0.le
          nlinarith
      _ ≤ s / g.β := div_le_div_of_nonneg_left hs g.beta_pos hμ.1.le
  rw [hind]
  exact (hon.integrable_indicator measurableSet_Ioc).integrableOn

private theorem RectangleRepresentation.weighted_min_div_nonneg {g : ExtendedGridPoint} (S : RectangleRepresentation g) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) :
    0 ≤ S.smoothedWeight μ * min (S.weightedIndicatorSum μ * μ) s / μ :=
  div_nonneg (mul_nonneg (S.smoothedWeight_mem_unit μ).1 (le_min (mul_nonneg (S.degreeIntegrand_nonneg μ) hμ.le) hs)) hμ.le

private theorem TowerConstants2.depthProfile_on_shell {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.windowBand j) :
    t.depthProfile μ = t.hConstants2 j := by
  unfold TowerConstants2.depthProfile
  split_ifs with hle
  · exact absurd hle (not_le.mpr (shell_gt_base hμ))
  by_cases hj : j < g.K
  · exact sum_shell_indicator_eq g (fun i => (t.hConstants2 i : ℝ)) hj hμ
  · rw [sum_shell_indicator_outside g _ (fun i hi h => hj (by rwa [mem_cells_unique h hμ] at hi)),
      t.zero j (not_lt.mp hj)]
    simp

theorem rect_tower_entropy_bound {g : ExtendedGridPoint} {L : ℕ} (hConstants2 : TowerConstants2 g L) {iA tA : ℕ} (hK : g.K ≤ 2 * L) (hL : L ≤ iA)
    (hiALeTA : iA ≤ tA) (htA : tA ≤ g.K) (h1 : ∀ i, iA ≤ i → i < tA → hConstants2.hConstants2 i = 1) (h0 : ∀ i, tA ≤ i → hConstants2.hConstants2 i = 0)
    {r m c M j₀ vr a top : ℝ} {F : ℝ → ℝ} (hD : DepthProfileBounds r hConstants2.n F hConstants2.depthProfile m c M j₀ vr a top)
    (hVrPos : vr = Real.exp (L * g.η)) (hGridLowerBound : j₀ = g.β * vr) (hH : r * a = g.β * Real.exp (tA * g.η))
    {P : ℕ} (hP : 2 ≤ P) (hRatioLe14 : 4 * (r * a) / P ≤ g.β * Real.exp (iA * g.η)) {s ϑ : ℝ} (hTheta13 : 0 ≤ ϑ)
    (hs : s = depth F hConstants2.depthProfile j₀ vr (r * a / P) ∨ (s = 0 ∧ depth F hConstants2.depthProfile j₀ vr (r * a / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (r * a / P), depth F hConstants2.depthProfile j₀ vr μ / μ) -
        4 * hConstants2.n * (g.β * Real.exp (iA * g.η)) / P - ϑ * Real.log (r * a / g.β) -
        4 * g.η * s * (g.K * g.η) ≤
      (g.intervalRect iA tA).cappedRectangleSumAboveCutoff (r * a) s P + (hConstants2.towerRect iA).cappedRectangleSumAboveCutoff (g.β * Real.exp (iA * g.η)) s P -
        s * Real.log P := by
  have hβ := g.beta_pos
  have hη := g.eta_pos
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hRAPos : 0 < r * a := by rw [hH]; positivity
  have hs0 : 0 ≤ s := by
    rcases hs with hs | ⟨hs, _⟩
    · rw [hs]; exact (depth_nonneg_and_le_min hD (div_pos hRAPos hP0)).1
    · rw [hs]
  have hBetaExpMono : ∀ x y : ℕ, x ≤ y → g.β * Real.exp (x * g.η) ≤ g.β * Real.exp (y * g.η) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hη.le))
      hβ.le
  have hBinomIntegrandOnCell : ∀ i < g.K, ∀ μ ∈ g.windowBand i,
      (hConstants2.towerRect iA).weightedIndicatorSum μ = if i < iA then (hConstants2.tensorPowBinomTerm i : ℝ) else 0 := by
    intro i hi μ hμ
    rw [RectangleRepresentation.degreeIntegrand_on_shell _ hi hμ]
    by_cases h' : i < iA <;> simp [TowerConstants2.towerRect, h']
  have hIndicatorIntegrandOnCell : ∀ i < g.K, ∀ μ ∈ g.windowBand i,
      (g.intervalRect iA tA).weightedIndicatorSum μ = if iA ≤ i ∧ i < tA then (1 : ℝ) else 0 := by
    intro i hi μ hμ
    rw [RectangleRepresentation.degreeIntegrand_on_shell _ hi hμ]
    by_cases h' : iA ≤ i ∧ i < tA <;> simp [ExtendedGridPoint.intervalRect, h']
  have hn1 : iA < tA → (1 : ℝ) ≤ hConstants2.n := by
    intro hlt
    have e2 : hConstants2.hConstants2 iA ≤ hConstants2.hConstants2 0 := hConstants2.anti (Nat.zero_le iA)
    rw [h1 iA le_rfl hlt] at e2
    show (1 : ℝ) ≤ (hConstants2.hConstants2 0 : ℝ)
    exact_mod_cast e2
  have hIntegrandZeroBelow : ∀ μ, μ ≤ g.β * Real.exp (iA * g.η) → (g.intervalRect iA tA).weightedIndicatorSum μ = 0 := by
    intro μ hμ
    by_cases h' : ∃ i < g.K, μ ∈ g.windowBand i
    · obtain ⟨i, hi, hMuMem10⟩ := h'
      rw [hIndicatorIntegrandOnCell i hi μ hMuMem10, if_neg]
      rintro ⟨hi1, -⟩
      have hlo : g.β * Real.exp (i * g.η) < μ := by
        simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hMuMem10
        exact hMuMem10.1
      linarith [hBetaExpMono iA i hi1]
    · push Not at h'
      exact RectangleRepresentation.degreeIntegrand_outside _ h'
  have hIntegrandOnIoc : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), (g.intervalRect iA tA).weightedIndicatorSum μ = 1 ∧
      (hConstants2.towerRect iA).weightedIndicatorSum μ = 0 := by
    rintro μ ⟨hlo, hhi⟩
    obtain ⟨i, hi1, hILtUpper, hMuMem10⟩ := exists_shell_of_between g hlo (hhi.trans_eq hH)
    have hILtK : i < g.K := by omega
    rw [hIndicatorIntegrandOnCell i hILtK μ hMuMem10, hBinomIntegrandOnCell i hILtK μ hMuMem10]
    simp [not_lt.mpr hi1, hi1, hILtUpper]
  have hIntegrandSumNonneg : ∀ μ, 0 ≤ (hConstants2.towerRect iA).weightedIndicatorSum μ + (g.intervalRect iA tA).weightedIndicatorSum μ := fun μ =>
    add_nonneg (RectangleRepresentation.degreeIntegrand_nonneg _ μ) (RectangleRepresentation.degreeIntegrand_nonneg _ μ)
  have hIntegrandSumLeN : ∀ μ, (hConstants2.towerRect iA).weightedIndicatorSum μ + (g.intervalRect iA tA).weightedIndicatorSum μ ≤ hConstants2.n := by
    intro μ
    by_cases h' : ∃ i < g.K, μ ∈ g.windowBand i
    · obtain ⟨i, hi, hMuMem10⟩ := h'
      rw [hBinomIntegrandOnCell i hi μ hMuMem10, hIndicatorIntegrandOnCell i hi μ hMuMem10]
      have hBinomTermLeN : (hConstants2.tensorPowBinomTerm i : ℝ) ≤ hConstants2.n := by
        show (hConstants2.tensorPowBinomTerm i : ℝ) ≤ (hConstants2.hConstants2 0 : ℝ)
        exact_mod_cast (Nat.sub_le _ _).trans (hConstants2.anti (Nat.zero_le i))
      by_cases hi' : i < iA
      · rw [if_pos hi', if_neg (by omega), add_zero]
        exact hBinomTermLeN
      · rw [if_neg hi', zero_add]
        split_ifs with h''
        · exact hn1 (by omega)
        · exact Nat.cast_nonneg _
    · push Not at h'
      rw [RectangleRepresentation.degreeIntegrand_outside _ h', RectangleRepresentation.degreeIntegrand_outside _ h', add_zero]
      exact Nat.cast_nonneg _
  have hfm : Measurable fun μ => (hConstants2.towerRect iA).weightedIndicatorSum μ + (g.intervalRect iA tA).weightedIndicatorSum μ :=
    (RectangleRepresentation.measurable_degreeIntegrand _).add (RectangleRepresentation.measurable_degreeIntegrand _)
  have hIntegrandSumZeroBelow : ∀ μ < g.β, (hConstants2.towerRect iA).weightedIndicatorSum μ + (g.intervalRect iA tA).weightedIndicatorSum μ = 0 := by
    intro μ hμ
    have h' : ∀ i < g.K, μ ∉ g.windowBand i := fun i _ h => absurd (shell_gt_base h) (not_lt.mpr hμ.le)
    rw [RectangleRepresentation.degreeIntegrand_outside _ h', RectangleRepresentation.degreeIntegrand_outside _ h', add_zero]
  have hf1 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a),
      (hConstants2.towerRect iA).weightedIndicatorSum μ + (g.intervalRect iA tA).weightedIndicatorSum μ = 1 := by
    intro μ hμ
    rw [(hIntegrandOnIoc μ hμ).1, (hIntegrandOnIoc μ hμ).2, zero_add]
  have hDepthBounds : ∀ μ ∈ Set.Ioc 0 (r * a), 0 ≤ depth F hConstants2.depthProfile j₀ vr μ ∧
      depth F hConstants2.depthProfile j₀ vr μ ≤ μ * ((hConstants2.towerRect iA).weightedIndicatorSum μ + (g.intervalRect iA tA).weightedIndicatorSum μ) := by
    rintro μ ⟨hμ0, hMuLeRA⟩
    refine ⟨(depth_nonneg_and_le_min hD hμ0).1, (depth_le_mul_threshold_drop hD ⟨hμ0, hMuLeRA⟩).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hμ0.le
    by_cases hμβ : μ ≤ g.β
    · have hTμ : hConstants2.depthProfile μ = hConstants2.n := by
        unfold TowerConstants2.depthProfile
        rw [if_pos hμβ]
        rfl
      have hScaledValueEqN : hConstants2.depthProfile (vr * μ) = hConstants2.n := by
        by_cases hWitness : vr * μ ≤ g.β
        · unfold TowerConstants2.depthProfile; rw [if_pos hWitness]; rfl
        · have hv' : vr * μ ≤ g.β * Real.exp (L * g.η) := by
            rw [hVrPos]
            nlinarith [Real.exp_pos (L * g.η)]
          obtain ⟨j, -, hJLtL, hj⟩ := exists_shell_of_between g (a := 0) (b := L) (by simpa using not_le.mp hWitness) hv'
          rw [TowerConstants2.depthProfile_on_shell hConstants2 hj, hConstants2.flat j hJLtL]
          rfl
      rw [hTμ, hScaledValueEqN, sub_self]
      exact hIntegrandSumNonneg μ
    · obtain ⟨i, -, hi, hMuMem10⟩ := exists_shell_of_between g (a := 0) (b := tA) (by simpa using not_le.mp hμβ)
        (hMuLeRA.trans_eq hH)
      have hILtK : i < g.K := by omega
      rw [TowerConstants2.depthProfile_on_shell hConstants2 hMuMem10, hVrPos, TowerConstants2.depthProfile_on_shell hConstants2 (shell_shift L hMuMem10), hBinomIntegrandOnCell i hILtK μ hMuMem10,
        hIndicatorIntegrandOnCell i hILtK μ hMuMem10]
      by_cases hILtIA : i < iA
      · rw [if_pos hILtIA, if_neg (by omega), add_zero]; unfold TowerConstants2.tensorPowBinomTerm
        rw [Nat.cast_sub (hConstants2.anti (Nat.le_add_right i L))]
      · rw [if_neg hILtIA, if_pos ⟨not_lt.mp hILtIA, hi⟩, h1 i (not_lt.mp hILtIA) hi, h0 (i + L) (by omega)]
        norm_num
  have hBetaLeRA : g.β ≤ r * a := by
    rw [hH]; exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have hBetaExpIALeRA : g.β * Real.exp (iA * g.η) ≤ r * a := by rw [hH]; exact hBetaExpMono iA tA hiALeTA
  have hIntegrandSumEstimate := monotone_log_integral_trunc_le (f := fun μ => (hConstants2.towerRect iA).weightedIndicatorSum μ + (g.intervalRect iA tA).weightedIndicatorSum μ)
    (de := depth F hConstants2.depthProfile j₀ vr) (n := (hConstants2.n : ℝ)) (β := g.β) (h := g.β * Real.exp (iA * g.η))
    (H := r * a) (P := (P : ℝ)) (s := s) (ϑ := ϑ) hIntegrandSumNonneg hIntegrandSumLeN hfm hIntegrandSumZeroBelow hf1 (monotoneOn_depth hD) hDepthBounds hβ hBetaLeRA
    (by positivity) hBetaExpIALeRA hP2 hRatioLe14 hTheta13 hs
  beta_reduce at hIntegrandSumEstimate
  have hI1 : (∫ μ in Set.Ioc (4 * (g.β * Real.exp (iA * g.η)) / P) (g.β * Real.exp (iA * g.η)),
        min (μ * ((hConstants2.towerRect iA).weightedIndicatorSum μ + (g.intervalRect iA tA).weightedIndicatorSum μ)) s / μ) ≤
      ∫ μ in Set.Ioi (4 * (g.β * Real.exp (iA * g.η)) / P),
        (hConstants2.towerRect iA).smoothedWeight μ * min ((hConstants2.towerRect iA).weightedIndicatorSum μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (hConstants2.towerRect iA).smoothedWeight μ * min ((hConstants2.towerRect iA).weightedIndicatorSum μ * μ) s / μ)]
    · apply setIntegral_mono_set (RectangleRepresentation.integrableOn_weighted_min_div _ hs0 _) _ Set.Ioc_subset_Ioi_self.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact RectangleRepresentation.weighted_min_div_nonneg _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [hIntegrandZeroBelow μ hμ.2, add_zero, RectangleRepresentation.smoothedWeight_mul_min _ (fun _ => rfl) hs0, mul_comm]
  have hI2 : (∫ μ in Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), min μ s / μ) ≤
      ∫ μ in Set.Ioi (4 * (r * a) / P), (g.intervalRect iA tA).smoothedWeight μ * min ((g.intervalRect iA tA).weightedIndicatorSum μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (g.intervalRect iA tA).smoothedWeight μ * min ((g.intervalRect iA tA).weightedIndicatorSum μ * μ) s / μ)]
    · have hsub : Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a) ⊆ Set.Ioi (4 * (r * a) / P) :=
        fun μ hμ => lt_of_le_of_lt hRatioLe14 hμ.1
      apply setIntegral_mono_set (RectangleRepresentation.integrableOn_weighted_min_div _ hs0 _) _ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact RectangleRepresentation.weighted_min_div_nonneg _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [RectangleRepresentation.smoothedWeight_mul_min _ (fun _ => rfl) hs0, (hIntegrandOnIoc μ hμ).1, one_mul]
  have hBinomIntegrandEstimate := (hConstants2.towerRect iA).tail_integral_sub_error_le (hi := g.β * Real.exp (iA * g.η)) (P := P) hs0 (by omega)
    (by positivity)
  have G2 := (g.intervalRect iA tA).tail_integral_sub_error_le (hi := r * a) (P := P) hs0 (by omega) hRAPos.le
  linarith

end ZeroEstimates
