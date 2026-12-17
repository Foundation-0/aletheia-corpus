/- Reading edition
Locates positive reals in exponential bands via a ceiling of log(μ/h)/η, and deduces that
grid-profile steps are band constant, decreasing, bounded by one, and interlaced for
scaled indicator weights.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.L.LevelInductionHypotheses

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridProfileSteps

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem lo_le_Y (sc : InfiniteDepthScaling) : sc.lo ≤ sc.Y := by
  have hNonzero : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := sc.ω.weightSum3
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := hNonzero
  exact (sc.bounded2 P hP).1.trans (sc.bounded2 P hP).2

theorem log_ceil_index_eq {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) {i : ℕ}
    (hμ : μ ∈ Set.Ioc (h * Real.exp (i * η)) (h * Real.exp ((i + 1) * η))) :
    0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = (i : ℤ) := by
  obtain ⟨h1, h2⟩ := hμ
  have hMuPos : 0 < μ := lt_trans (by positivity) h1
  refine ⟨hMuPos, ?_⟩
  have hq : 0 < μ / h := div_pos hMuPos hh
  have l1 : (i : ℝ) * η < Real.log (μ / h) := by
    rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
    linarith [mul_comm h (Real.exp (i * η))]
  have hLogRatioLe6 : Real.log (μ / h) ≤ ((i : ℝ) + 1) * η := by
    rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
    linarith [mul_comm h (Real.exp ((i + 1) * η))]
  have a1 : (i : ℝ) < Real.log (μ / h) / η := by rw [lt_div_iff₀ hη]; exact l1
  have a2 : Real.log (μ / h) / η ≤ (i : ℝ) + 1 := by rw [div_le_iff₀ hη]; exact hLogRatioLe6
  have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  omega

theorem mem_band_of_ceil_index {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ)
    (hk : 0 ≤ ⌈Real.log (μ / h) / η⌉ - 1) :
    μ ∈ Set.Ioc (h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) * η))
      (h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) + 1) * η)) := by
  have hc : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℝ) = ((⌈Real.log (μ / h) / η⌉ : ℤ) : ℝ) - 1 := by
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℤ) = ⌈Real.log (μ / h) / η⌉ - 1 :=
      Int.toNat_of_nonneg hk
    exact_mod_cast h1
  rw [hc]
  have c1 := Int.ceil_lt_add_one (Real.log (μ / h) / η)
  have c2 := Int.le_ceil (Real.log (μ / h) / η)
  have hq : 0 < μ / h := div_pos hμ hh
  have l1 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η < Real.log (μ / h) := by
    have h3 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) < Real.log (μ / h) / η := by linarith
    rwa [lt_div_iff₀ hη] at h3
  have hLogRatioLe6 : Real.log (μ / h) ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η := by
    have h3 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) := by linarith
    rwa [div_le_iff₀ hη] at h3
  constructor
  · have h4 := (Real.lt_log_iff_exp_lt hq).1 l1
    rw [lt_div_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η))]
  · have h4 := (Real.log_le_iff_le_exp hq).1 hLogRatioLe6
    rw [div_le_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η))]

theorem exists_band_of_step_ne_zero {h η : ℝ} {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : ExtendedGridPoint) (hBetaEq6 : g.β = h) (hEtaEq9 : g.η = η) {j : ℕ} {μ : ℝ} (hNonzero : P.toBoundedStep h η j μ ≠ 0) :
    ∃ i ∈ Finset.Ico 0 (0 + k₁.toNat), μ ∈ g.schemeTensor i := by
  have hh : 0 < h := hBetaEq6 ▸ g.betaPos
  have hη : 0 < η := hEtaEq9 ▸ g.etaPos
  unfold WeightSystem.toBoundedStep at hNonzero
  split_ifs at hNonzero with hμ
  · obtain ⟨h1, h2⟩ := hP.2.2.2 _ _ hNonzero
    refine ⟨(⌈Real.log (μ / h) / η⌉ - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_Ico, zero_add]
      omega
    · unfold ExtendedGridPoint.schemeTensor
      rw [hBetaEq6, hEtaEq9]
      exact mem_band_of_ceil_index hh hη hμ (by omega)
  · exact absurd rfl hNonzero

theorem step_isBandConstant {h η : ℝ} {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : ExtendedGridPoint) (hBetaEq6 : g.β = h) (hEtaEq9 : g.η = η) (hKEq3 : g.K = k₁.toNat) : g.IsBandConstant (P.toBoundedStep h η) := by
  have hh : 0 < h := hBetaEq6 ▸ g.betaPos
  have hη : 0 < η := hEtaEq9 ▸ g.etaPos
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hoff => ?_⟩
  · unfold ExtendedGridPoint.schemeTensor at hμ hμ'
    rw [hBetaEq6, hEtaEq9] at hμ hμ'
    obtain ⟨p1, e1⟩ := log_ceil_index_eq hh hη hμ
    obtain ⟨p2, e2⟩ := log_ceil_index_eq hh hη hμ'
    unfold WeightSystem.toBoundedStep
    simp only [p1, p2, ↓reduceIte, e1, e2]
  · by_contra hNonzero
    obtain ⟨i, hi, hmem⟩ := exists_band_of_step_ne_zero hP hk₀ g hBetaEq6 hEtaEq9 hNonzero
    simp only [Finset.mem_Ico, zero_add] at hi
    exact hoff i (hKEq3 ▸ hi.2) hmem

theorem step_decreasing_and_le_one {h η : ℝ} {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) :
    IsDecreasingProfile m (P.toBoundedStep h η) ∧ ∀ j μ, P.toBoundedStep h η j μ ≤ 1 := by
  have hle : ∀ j μ, P.toBoundedStep h η j μ ≤ 1 := by
    intro j μ
    unfold WeightSystem.toBoundedStep
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, hle⟩
  · unfold WeightSystem.toBoundedStep
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
      (((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil)
  · unfold WeightSystem.toBoundedStep
    split_ifs
    · exact hP.1 _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold WeightSystem.toBoundedStep
    split_ifs
    · exact hP.2.2.1 _ _ hj
    · rfl

theorem scaled_indicator_interlaced {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ) {h η : ℝ}
    {A : ℝ≥0} {f : σ → ℤ → ℕ} (hA1 : 1 / 2 ≤ A) (hA2 : A ≤ 1)
    (hLoUp : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1) :
    IsAdmissibleZeta.isInterlacedProfile e (boundedStepFamily h η (scaledIndicatorWeights A f)) := by
  have hHalfLeA : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hA1
  intro π j μ
  simp only [boundedStepFamily, scaledIndicatorWeights, scaleWeights2, WeightSystem.toBoundedStep, WeightSystem.indicatorBelow]
  by_cases h0 : 0 < μ
  · simp only [h0, ↓reduceIte]
    obtain ⟨p1, p2⟩ := hLoUp π (⌈Real.log (μ / h) / η⌉ - 1)
    generalize f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) = a at p1 p2 ⊢
    generalize f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) = b at p1 p2 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs <;> first | omega | simp
    · split_ifs <;> first | omega | simp
    · split_ifs <;> simp [hA2]
    · split_ifs <;> first | omega | (simp; done) | (simp; right; linarith)
  · simp [h0]

end ZetaTheory.GridProfileSteps
