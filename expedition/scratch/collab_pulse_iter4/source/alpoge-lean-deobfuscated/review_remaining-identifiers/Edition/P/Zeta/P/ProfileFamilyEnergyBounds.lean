/- Reading edition
Bounds weighted truncation profiles built from integer step data, showing they are
decreasing, supported in a window, and bounded by 51n, then combines these estimates into
a norm bound for a binomial cone point.
-/

module

public import P.Zeta.L.LocalRealizabilityBudgets
public import P.Zeta.L.LogGridStepProfiles
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.G.GatheredPointEnergyComparisons
public import P.ZeroEstimates.W.WeightedConeSumIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.ProfileEnergyBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem binomial_matrix_neg_apply_cancel2 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ProjectiveLineShells.binomialMatrix (-s) (ProjectiveLineShells.binomialMatrix s Z) = Z := by
  unfold ProjectiveLineShells.binomialMatrix
  rw [Matrix.mulVec_mulVec, ProjectiveLineShells.pascalShiftMatrix_mul, neg_add_cancel, ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]

theorem binomial_matrix_apply_neg_cancel {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ProjectiveLineShells.binomialMatrix s (ProjectiveLineShells.binomialMatrix (-s) Z) = Z := by
  unfold ProjectiveLineShells.binomialMatrix
  rw [Matrix.mulVec_mulVec, ProjectiveLineShells.pascalShiftMatrix_mul, add_neg_cancel, ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]

theorem toBoundedStep_le_one (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) : WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η j μ ≤ 1 := by
  simp only [WeightSystem.toBoundedStep, WeightSystem.indicatorBelow]
  split_ifs <;> simp

theorem support_of_shifted_bounded_step {β₀ η h : ℝ} {n : ℕ} {g : ℤ → ℕ} (hg : isAdmissibleProfile β₀ η n g) (hη : 0 < η) (hh : 0 < h)
    (k' : ℕ) {j : ℕ} {μ : ℝ} (hNonzero : WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => g k - k') h η j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  simp only [WeightSystem.toBoundedStep, WeightSystem.indicatorBelow] at hNonzero
  by_cases hμ : 0 < μ
  swap
  · rw [if_neg hμ] at hNonzero
    exact absurd rfl hNonzero
  rw [if_pos hμ] at hNonzero
  set x := Real.log (μ / h) / η with hx
  set k : ℤ := ⌈x⌉ - 1 with hk
  by_cases hj : j < g k - k'
  swap
  · rw [if_neg hj] at hNonzero
    exact absurd rfl hNonzero
  have hgk : g k ≠ 0 := by omega
  obtain ⟨hCardNe2, hSmulMem3⟩ := hg.2 k hgk
  have hgn := hg.1 k
  have hx0 : 0 < x := Int.one_le_ceil_iff.1 (by omega)
  have hx1 : x ≤ (k : ℝ) + 1 := by
    have h1 := Int.le_ceil x
    have h2 : ((⌈x⌉ : ℤ) : ℝ) = (k : ℝ) + 1 := by rw [hk]; push_cast; ring
    linarith
  have hMuDivHPos : 0 < μ / h := div_pos hμ hh
  have hLogMuDivHEqXEta : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  have hLogMuDivHPos : 0 < Real.log (μ / h) := by rw [hLogMuDivHEqXEta]; exact mul_pos hx0 hη
  have hLogMuDivHLeBetaZero : Real.log (μ / h) ≤ β₀ := by
    have := mul_le_mul_of_nonneg_right hx1 hη.le
    rw [hLogMuDivHEqXEta]
    linarith
  have he := Real.exp_log hMuDivHPos
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : 1 < μ / h := by
      rw [← he, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 hLogMuDivHPos
    exact (one_lt_div hh).1 h1
  · have h1 : μ / h ≤ Real.exp β₀ := by
      rw [← he]
      exact Real.exp_le_exp.2 hLogMuDivHLeBetaZero
    rw [div_le_iff₀ hh] at h1
    linarith

theorem halved_truncate_withinBounds {β₀ η : ℝ} {n m : ℕ} {g : ℤ → ℕ} (hg : isAdmissibleProfile β₀ η n g) (hη : 0 < η) (hnm : n ≤ m)
    (k' : ℕ) : (WeightSystem.indicatorBelow fun k => g k - k').withinBounds m 0 (levelCount2 β₀ η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [WeightSystem.indicatorBelow]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · simp only [WeightSystem.indicatorBelow]
    split_ifs <;> simp
  · simp only [WeightSystem.indicatorBelow]
    have := hg.1 k
    rw [if_neg (by omega)]
  · simp only [WeightSystem.indicatorBelow] at hNonzero
    by_cases hj : j < g k - k'
    · obtain ⟨hCardNe2, hSmulMem3⟩ := hg.2 k (by omega)
      refine ⟨hCardNe2, ?_⟩
      unfold levelCount2
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      linarith
    · rw [if_neg hj] at hNonzero
      exact absurd rfl hNonzero

theorem isDecreasingProfile_sum2 {m : ℕ} {ι : Type} (t : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i, IsDecreasingProfile m (a i)) :
    IsDecreasingProfile m (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i).add ih

section JetIndex

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

theorem profileFamily_apply (r : ℕ) (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    profileMonomialTable (n := n) f h η r β i j μ =
      ((r - (i : ℕ) : ℕ) : ℝ≥0) * WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f β.1 k - β.2.1) h η j μ +
        ∑ k' : Fin n, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f β.1 k - k') h η j μ := by
  simp only [profileMonomialTable, linearStageWeights, profile2, totalIndicatorProfile, Finset.sum_apply]

theorem profileFamily_support_of_ne_zero {β₀ : ℝ} (hw : ∀ t, isAdmissibleProfile β₀ η n (f t)) (hη : 0 < η) (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (hNonzero : profileMonomialTable (n := n) f h η r β i j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  by_contra hc
  have hz : ∀ k' : ℕ, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f β.1 k - k') h η j μ = 0 := fun k' => by
    by_contra h'
    exact hc (support_of_shifted_bounded_step (hw β.1) hη hh k' h')
  apply hNonzero
  rw [profileFamily_apply]
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem profileFamily_le_fiftyone_mul (β : Fin N × Fin n × Fin M) (i : Fin (fiftyTimes n + 1)) (j : ℕ) (μ : ℝ) :
    (profileMonomialTable (n := n) f h η (fiftyTimes n) β i j μ : ℝ) ≤ 51 * n := by
  rw [profileFamily_apply]
  have h1 := toBoundedStep_le_one (fun k => f β.1 k - β.2.1) h η j μ
  have h2 : ∑ k' : Fin n, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f β.1 k - k') h η j μ ≤ n := by
    calc _ ≤ ∑ idx10 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun k' _ => toBoundedStep_le_one _ h η j μ
      _ = n := by simp
  have h3 : ((fiftyTimes n - (i : ℕ) : ℕ) : ℝ≥0) ≤ 50 * n := by
    have : fiftyTimes n - (i : ℕ) ≤ 50 * n := by unfold fiftyTimes; omega
    exact_mod_cast this
  have key : ((fiftyTimes n - (i : ℕ) : ℕ) : ℝ≥0) * WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f β.1 k - β.2.1) h η j μ +
      ∑ k' : Fin n, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f β.1 k - k') h η j μ ≤ 51 * n := by
    have h5 := add_le_add (mul_le_mul' h3 h1) h2
    have hFiftyMulNAddNEq : (50 * n : ℝ≥0) * 1 + n = 51 * n := by ring
    rw [hFiftyMulNAddNEq] at h5
    exact h5
  exact_mod_cast key

theorem profileFamily_isDecreasing {β₀ : ℝ} {m : ℕ} (hw : ∀ t, isAdmissibleProfile β₀ η n (f t)) (hη : 0 < η) (hnm : n ≤ m) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) : IsDecreasingProfile m (profileMonomialTable (n := n) f h η r β i) := by
  have e : profileMonomialTable (n := n) f h η r β i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • profile2 f h η β + totalIndicatorProfile (n := n) f h η β.1 := by
    funext j μ
    rfl
  rw [e]
  refine (IsDecreasingProfile.smul (WeightSystem.toBoundedStep_isBounded (halved_truncate_withinBounds (hw β.1) hη hnm _) h η) _).add ?_
  unfold totalIndicatorProfile
  exact isDecreasingProfile_sum2 _ fun k' => WeightSystem.toBoundedStep_isBounded (halved_truncate_withinBounds (hw β.1) hη hnm _) h η

end JetIndex

theorem crossEnergy_le_of_support_bound {rangeSize n : ℕ} {a : ℕ → ℝ → ℝ≥0} {C h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hC : ∀ m μ, (a m μ : ℝ) ≤ C) (hs : ∀ m μ, a m μ ≠ 0 → m < n ∧ h < μ ∧ μ ≤ h * Real.exp β) :
    crossEnergy rangeSize a a ≤ n * (C ^ 2 * β) := by
  set H := h * Real.exp β with hH
  have hHLeUpperH : h ≤ H := by rw [hH]; exact le_mul_of_one_le_right hh.le (Real.one_le_exp hβ)
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ if m < n then C ^ 2 * β else 0 := by
    intro m
    by_cases hm : m < n
    · rw [if_pos hm]
      have hg : Integrable ((Set.Ioc h H).indicator fun μ => C ^ 2 * μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
        refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
        exact ((continuousOn_const.mul (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h H) =>
          (ne_of_gt (lt_of_lt_of_le hh hμ.1)))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
          ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ := by
            refine integral_mono_of_nonneg ?_ hg ?_
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              have hμ0 : (0 : ℝ) < μ := hμ
              by_cases h0 : a m μ = 0
              · simp only [h0, NNReal.coe_zero, zero_mul, zero_div]
                exact Set.indicator_nonneg
                  (fun x hx => mul_nonneg (sq_nonneg C) (inv_nonneg.2 (lt_trans hh hx.1).le)) μ
              · obtain ⟨-, h1, h2⟩ := hs m μ h0
                show (a m μ : ℝ) * a m μ / μ ≤ (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ
                rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h H from ⟨h1, h2⟩), div_eq_mul_inv]
                have ha0 : (0 : ℝ) ≤ a m μ := (a m μ).2
                have hABound := hC m μ
                have hsq : (a m μ : ℝ) * a m μ ≤ C ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 hμ0.le)
        _ = C ^ 2 * β := by
            rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.2 (show Set.Ioc h H ⊆ Set.Ioi 0 from fun x hx => lt_trans hh hx.1), ← intervalIntegral.integral_of_le hHLeUpperH,
              intervalIntegral.integral_const_mul, integral_inv_of_pos hh (lt_of_lt_of_le hh hHLeUpperH), hH,
              mul_div_cancel_left₀ _ hh.ne', Real.log_exp]
    · rw [if_neg hm]
      have h0 : ∀ μ, a m μ = 0 := fun μ => by
        by_contra h'
        exact hm (hs m μ h').1
      simp [h0]
  unfold crossEnergy
  calc ∑ m ∈ Finset.range rangeSize, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ m ∈ Finset.range rangeSize, (if m < n then C ^ 2 * β else 0) := Finset.sum_le_sum fun m _ => key m
    _ ≤ n * (C ^ 2 * β) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg C) hβ)
      have hcard : ((Finset.range rangeSize).filter fun m => m < n).card ≤ n := by
        calc _ ≤ (Finset.range n).card := Finset.card_le_card fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
              exact hm.2
          _ = n := Finset.card_range n
      exact_mod_cast hcard

theorem weighted_width_sq_le {N n M d : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {β : ℝ} (hBetaNonneg2 : 0 ≤ β) (hOneLeBeta3 : β ≤ 1 / 100) :
    ((N * (n * M) * (fiftyTimes n + 1) * d : ℕ) : ℝ) * ((n : ℝ) * (((invSqrtGridCard N n M : ℝ) * (51 * n)) ^ 2 * β)) ≤
      2000 * d * (n : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with hNZero | hnpos
  · subst hNZero
    simp
  have hX : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hN hnpos) hM
  have hScaleSqEqInvProduct : ((invSqrtGridCard N n M : ℝ)) ^ 2 = (((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold invSqrtGridCard
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hX.le _), ← Real.rpow_natCast, ← Real.rpow_mul hX.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hcast : ((N * (n * M) * (fiftyTimes n + 1) * d : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d := by
    unfold fiftyTimes
    push_cast
    ring
  have hProductMulInvEqOne : ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hX.ne'
  have hDCastNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  rw [hcast, mul_pow, hScaleSqEqInvProduct]
  calc ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d * (n * ((((N * n * M : ℕ) : ℝ))⁻¹ * (51 * n) ^ 2 * β))
      = (((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹) * ((50 * n + 1) * d * n * (51 * n) ^ 2 * β) := by
        ring
    _ = (50 * n + 1) * d * n * (51 * n) ^ 2 * β := by rw [hProductMulInvEqOne, one_mul]
    _ ≤ (50 * n + 1) * d * n * (51 * n) ^ 2 * (1 / 100) := by gcongr
    _ ≤ 2000 * d * (n : ℝ) ^ 4 := by
        have key : 0 ≤ (d : ℝ) * (n : ℝ) ^ 3 * (6995 * n - 260.1) :=
          mul_nonneg (mul_nonneg hDCastNonneg (pow_nonneg (by linarith) 3)) (by linarith)
        nlinarith [key]

end ZetaTheory.GridApproximation.ProfileEnergyBounds

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem normFromZero_binomialConePoint_le (w : Setup2 L) (sc : InfiniteDepthScaling) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ)
    (hAdmissible22 : UnitIntervalModel sc.ω sc.n n f β₀ h η) (hN : 1 ≤ N) (hM : 1 ≤ M) (P : Nat.Primes) (hP : P ∈ sc.ω.S)
    (s : ZMod ((P : ℕ) ^ sc.n))
    (E : ((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n))
    (hE : Uniform2 (fun o i => E i o)) :
    norm2 (binomialConePoint w P sc.n (fun β i => invSqrtGridCard N n M • profileMonomialTable (n := n) f h η (fiftyTimes n) β i) (fun _ => s) E) ^ 2 ≤
      2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 := by
  obtain ⟨etaValue, hη, -, hnn, hwf, hβ, hLower, hJoinSpec⟩ := hAdmissible22
  have h7 := sc.ω.primeGe P hP
  set A : ((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun ν => invSqrtGridCard N n M • profileMonomialTable (n := n) f h η (fiftyTimes n) ν.1.1 ν.1.2 with hA
  have hU : Uniform2 fun o (ν : ((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × (L ≃ₐ[ℚ] L)) =>
      ProjectiveLineShells.binomialMatrix s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2 := by
    let Φ : ((((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) ≃
        ((((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x ν => ProjectiveLineShells.binomialMatrix s (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        invFun := fun x ν => ProjectiveLineShells.binomialMatrix (-s) (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        left_inv := fun x => by
          funext ν
          show ProjectiveLineShells.binomialMatrix (-s) (ProjectiveLineShells.binomialMatrix s fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [ProfileEnergyBounds.binomial_matrix_neg_apply_cancel2]
        right_inv := fun x => by
          funext ν
          show ProjectiveLineShells.binomialMatrix s (ProjectiveLineShells.binomialMatrix (-s) fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [ProfileEnergyBounds.binomial_matrix_apply_neg_cancel] }
    exact Locality.nondegenerate_comp_equiv hE Φ
  have hst : ∀ ν, IsDecreasingProfile sc.n (A ν) := fun ν =>
    (ProfileEnergyBounds.profileFamily_isDecreasing f h η hwf hη hnn (fiftyTimes n) ν.1.1 ν.1.2).smul _
  have hip := ZetaTheory.RealizationSystem.GatheredEnergyEstimates.gram_cone_sum_eq_sum_block_min_gram w.toBase5 h7 hst hst
    (E := fun ν o => ProjectiveLineShells.binomialMatrix s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) (by convert hU)
  have hsupp : ∀ ν j μ, A ν j μ ≠ 0 → j < n ∧ h < μ ∧ μ ≤ h * Real.exp (max β₀ 0) := by
    intro ν j μ hNonzero
    have hne' : profileMonomialTable (n := n) f h η (fiftyTimes n) ν.1.1 ν.1.2 j μ ≠ 0 := by
      intro h0
      apply hNonzero
      simp [hA, h0]
    obtain ⟨h1, h2, h3⟩ := ProfileEnergyBounds.profileFamily_support_of_ne_zero f h η hwf hη etaValue (fiftyTimes n) ν.1.1 ν.1.2 hne'
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_max_left _ _)) etaValue.le)⟩
  have hExpMaxBetaZeroLtTwo : Real.exp (max β₀ 0) < 2 := by
    calc Real.exp (max β₀ 0) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 (max_le hβ (by norm_num))
      _ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by have := Real.log_two_gt_d9; linarith)
      _ = 2 := Real.exp_log two_pos
  have hASupportBounds : ∀ ν j μ, A ν j μ ≠ 0 → 1 < μ ∧ μ < 2 * h := by
    intro ν j μ hNonzero
    obtain ⟨-, h2, h3⟩ := hsupp ν j μ hNonzero
    have h4 := mul_lt_mul_of_pos_left hExpMaxBetaZeroLtTwo etaValue
    exact ⟨lt_of_le_of_lt hLower h2, by linarith⟩
  have hALeScaleMulFiftyOneN : ∀ ν j μ, (A ν j μ : ℝ) ≤ (invSqrtGridCard N n M : ℝ) * (51 * n) := by
    intro ν j μ
    have h1 := ProfileEnergyBounds.profileFamily_le_fiftyone_mul f h η ν.1.1 ν.1.2 j μ
    simp only [hA, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h1 (invSqrtGridCard N n M).2
  have hASelfPairingBound : ∀ ν, ZeroEstimates.Cone.blockMinGram (P : ℕ) sc.n (A ν) (A ν) ≤
      n * (((invSqrtGridCard N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) := by
    intro ν
    rw [ZetaTheory.RealizationSystem.GatheredEnergyEstimates.block_min_gram_eq_of_window_support w.uniform_zilber_pink_of_reduction (hJoinSpec P hP) (hASupportBounds ν) (hASupportBounds ν)]
    exact ProfileEnergyBounds.crossEnergy_le_of_support_bound etaValue (le_max_right _ _) (hALeScaleMulFiftyOneN ν) (hsupp ν)
  rw [← inner_self]
  refine (le_of_eq hip).trans ?_
  calc ∑ ν, ZeroEstimates.Cone.blockMinGram (P : ℕ) sc.n (A ν) (A ν)
      ≤ ∑ idx21 : ((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × (L ≃ₐ[ℚ] L),
          (n : ℝ) * (((invSqrtGridCard N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) :=
        Finset.sum_le_sum fun ν _ => hASelfPairingBound ν
    _ = ((N * (n * M) * (fiftyTimes n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) *
          ((n : ℝ) * (((invSqrtGridCard N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin]
    _ ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 :=
        ProfileEnergyBounds.weighted_width_sq_le hN hM (le_max_right _ _) (max_le hβ (by norm_num))

end ZetaTheory.GridApproximation
