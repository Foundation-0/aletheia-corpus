/- Reading edition
Combines estimates at the distinct frequencies 0 and ±γ to bound the signed spectral
integral for small δ and the absolute weighted transform energy uniformly.
-/

module

public import P.Zeta.S.ShiftedTargetTransformBounds
public import P.Zeta.G.GroupCorrelationQuadraticForm
public import P.Zeta.L.LocalSpectralWeightExpansion
public import P.Zeta.L.LocalPoissonKernelLimit
public import P.Zeta.S.SeparatedPoissonIntegralComparison
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ZetaTheory.SpectralPositivity

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem target_centers_separated {γ r : ℝ} (hr : 0 < r) (hγ : γ ≠ 0 → 3 * r ≤ |γ|) :
    ∀ c ∈ ({0, γ, -γ} : Finset ℝ), ∀ c' ∈ ({0, γ, -γ} : Finset ℝ), c ≠ c' → 2 * r < |c - c'| := by
  intro c hc c' hc' hCNeCPrime
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
  rcases eq_or_ne γ 0 with h0 | h0
  · subst h0
    simp only [neg_zero, or_self] at hc hc'
    exact absurd (hc.trans hc'.symm) hCNeCPrime
  · have h3 := hγ h0
    have f1 : |0 - γ| = |γ| := by rw [zero_sub, abs_neg]
    have f2 : |0 - -γ| = |γ| := by rw [zero_sub, neg_neg]
    have hFirstStep7 : |γ - 0| = |γ| := by rw [sub_zero]
    have hAbsGammaSubNeg : |γ - -γ| = 2 * |γ| := by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    have hAbsNegGammaSubZero : |-γ - 0| = |γ| := by rw [sub_zero, abs_neg]
    have hAbsNegGammaSubGamma : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hCNeCPrime
        | (simp only [f1, f2, hFirstStep7, hAbsGammaSubNeg, hAbsNegGammaSubZero, hAbsNegGammaSubGamma]; linarith)

theorem log_two_le_weight_mass {u0 T : ℝ} (hu0 : 1 ≤ u0) (hT : u0 ≤ T) :
    Real.log 2 ≤ logScaleBound u0 T := by
  unfold logScaleBound
  have hpos : (0 : ℝ) < u0 := by linarith
  have h1 : (2 : ℝ) ≤ 1 + T / u0 := by
    have : 1 ≤ T / u0 := by rw [le_div_iff₀ hpos]; linarith
    linarith
  have h2 : Real.log 2 ≤ Real.log (1 + T / u0) := Real.log_le_log (by norm_num) h1
  have h3 : 0 ≤ Real.log (1 + T / u0) := (Real.log_nonneg (by norm_num)).trans h2
  nlinarith

set_option maxHeartbeats 800000 in
theorem exists_target_spectral_bounds (D : LogDerivDecomposition sh) (γ : ℝ) {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T u0 : ℝ, 1 ≤ u0 → u0 ≤ T →
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.explicitFormulaPairing T δ (target γ ψ u0 T) ≤
          Real.pi * ∑ c ∈ ({0, γ, -γ} : Finset ℝ),
            (correlationForm (D.weightedZeroMultiplicity c) (fun τ => truncFourier T (target γ ψ u0 T τ) c)).re +
          C * (logScaleBound u0 T + 1)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.weightedL2Energy T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * logScaleBound u0 T ^ 2) := by
  classical
  set S : Finset ℝ := {0, γ, -γ} with hS
  choose radiusFun hrf Mf hMf using fun (k : D.idx) (c : ℝ) => spectral_weight_sub_order_kernel_bdd D k c
  set X : ℝ := ∑ k, ∑ c ∈ S, 1 / radiusFun k c with hX
  have hinv : ∀ k c, 0 ≤ 1 / radiusFun k c := fun k c => (one_div_pos.2 (hrf k c)).le
  have hXNonneg : 0 ≤ X := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => hinv k c
  set ρ : ℝ := if γ = 0 then 1 else |γ| / 3 with hRhoDef2
  have hρ : 0 < ρ := by
    rw [hRhoDef2]
    split_ifs with h
    · norm_num
    · exact div_pos (abs_pos.2 h) (by norm_num)
  set r : ℝ := min (min 1 ρ) (1 / (1 + X)) with hrDef
  have hr0 : 0 < r := lt_min (lt_min one_pos hρ) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrLeRho : r ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hRadiusLower2 : ∀ k, ∀ c ∈ S, r ≤ radiusFun k c := by
    intro k c hc
    have h1 : 1 / radiusFun k c ≤ X :=
      (Finset.single_le_sum (f := fun c => 1 / radiusFun k c) (fun c _ => hinv k c) hc).trans
        (Finset.single_le_sum (f := fun k => ∑ c ∈ S, 1 / radiusFun k c)
          (fun k _ => Finset.sum_nonneg fun c _ => hinv k c) (Finset.mem_univ k))
    have hpos := hrf k c
    have h2 : 1 / (1 + X) ≤ radiusFun k c := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hpos] at h1
      nlinarith
    exact (min_le_right _ _).trans h2
  set M : ℝ := ∑ k, ∑ c ∈ S, |Mf k c| with hMDef4
  have hMNonneg : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  have hMfLeM : ∀ k, ∀ c ∈ S, Mf k c ≤ M := by
    intro k c hc
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun c => |Mf k c|)
      (fun c _ => abs_nonneg _) hc).trans (Finset.single_le_sum
        (f := fun k => ∑ c ∈ S, |Mf k c|) (fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _)
        (Finset.mem_univ k)))
  have hsep : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → 2 * r < |c - c'| := by
    refine target_centers_separated hr0 fun h => ?_
    have : ρ = |γ| / 3 := by rw [hRhoDef2, if_neg h]
    linarith
  obtain ⟨kernelBound, hKernelAux, hKernelEstimate⟩ := exists_uniform_shifted_weight_bound D γ
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hnNonneg : 0 ≤ n := Nat.cast_nonneg _
  set A : ℝ := D.coefNormSum with hA
  have hANonneg : 0 ≤ A := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  set K : ℝ := (Fintype.card D.idx : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hAMulSumNonneg : 0 ≤ A * (72 * n * M + 24 * n * kernelBound / r ^ 2) := by positivity
  have hKMulKernelNonneg : 0 ≤ K * (60 * n * kernelBound) := by positivity
  refine ⟨A * (72 * n * M + 24 * n * kernelBound / r ^ 2) + 1 + K * (60 * n * kernelBound), by linarith,
    fun T u0 hu0 hT => ?_⟩
  have huZeroPos : 0 < u0 := by linarith
  have hTNonneg : 0 ≤ T := by linarith
  set B : ℝ := logScaleBound u0 T with hBDef4
  have hLogTwoLeB : Real.log 2 ≤ B := log_two_le_weight_mass hu0 hT
  have hTwoThirdsLeB : 2 / 3 ≤ B := by linarith [Real.log_two_gt_d9]
  have hB0 : 0 ≤ B := by linarith
  set F : G → ℝ → ℝ := target γ ψ u0 T with hFDef3
  have hFc : ∀ τ, Continuous (truncFourier T (F τ)) := continuous_target_transform γ ψ huZeroPos hTNonneg
  set N : ℝ → ℝ := fun t => ∑ τ : G, ‖truncFourier T (F τ) t‖ ^ 2 with hNDef5
  have hNContinuous : Continuous N := continuous_finset_sum _ fun τ _ => ((hFc τ).norm).pow 2
  have hNNonneg : ∀ t, 0 ≤ N t := fun t => Finset.sum_nonneg fun τ _ => sq_nonneg _
  set g : ℝ → ℝ := fun t => 1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2)
    with hgDef2
  have hNPointwiseBound : ∀ t, N t ≤ 3 * n * (2 * (B ^ 2 + 4)) * g t := by
    intro t
    refine (sum_sq_target_transform_le hψ huZeroPos hTNonneg t).trans ?_
    have h1 := weightTransform_sq_decay huZeroPos hTNonneg t
    have h2 := weightTransform_sq_decay huZeroPos hTNonneg (t + γ)
    have h3 := weightTransform_sq_decay huZeroPos hTNonneg (t - γ)
    have hThreeNNonneg : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖weightTransform u0 T t‖ ^ 2 + ‖weightTransform u0 T (t + γ)‖ ^ 2 +
          ‖weightTransform u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (2 * (B ^ 2 + 4) / (1 + t ^ 2) +
          2 * (B ^ 2 + 4) / (1 + (t + γ) ^ 2) + 2 * (B ^ 2 + 4) / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [hgDef2]; ring
  have hAwayBound : ∀ t, (∀ c ∈ S, r < |t - c|) → N t ≤ 3 * n * (8 / r ^ 2) * g t := by
    intro t ht
    have h0 := ht 0 (by rw [hS]; simp)
    have h1 := ht (-γ) (by rw [hS]; simp)
    have h2 := ht γ (by rw [hS]; simp)
    rw [sub_zero] at h0
    rw [sub_neg_eq_add] at h1
    refine (sum_sq_target_transform_le hψ huZeroPos hTNonneg t).trans ?_
    have e1 := weightTransform_sq_decay_away huZeroPos hTNonneg hr0 hr1 h0.le
    have e2 := weightTransform_sq_decay_away huZeroPos hTNonneg hr0 hr1 h1.le
    have hRadiusEstimate := weightTransform_sq_decay_away huZeroPos hTNonneg hr0 hr1 h2.le
    have hThreeNNonneg : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖weightTransform u0 T t‖ ^ 2 + ‖weightTransform u0 T (t + γ)‖ ^ 2 +
          ‖weightTransform u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (8 / r ^ 2 / (1 + t ^ 2) +
          8 / r ^ 2 / (1 + (t + γ) ^ 2) + 8 / r ^ 2 / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [hgDef2]; ring
  have hNormSqMeasurable : Measurable fun t : ℝ => ENNReal.ofReal (‖weightTransform u0 T t‖ ^ 2) :=
    ((continuous_weightTransform huZeroPos hTNonneg).norm.pow 2).measurable.ennreal_ofReal
  have hLIntegralNBound : ∫⁻ t, ENNReal.ofReal (N t) ≤ ENNReal.ofReal (72 * n * B) := by
    have hIntegralShiftAdd : ∫⁻ t, ENNReal.ofReal (‖weightTransform u0 T (t + γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖weightTransform u0 T t‖ ^ 2) :=
      lintegral_add_right_eq_self (fun t => ENNReal.ofReal (‖weightTransform u0 T t‖ ^ 2)) γ
    have hIntegralShiftSub : ∫⁻ t, ENNReal.ofReal (‖weightTransform u0 T (t - γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖weightTransform u0 T t‖ ^ 2) :=
      lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (‖weightTransform u0 T t‖ ^ 2)) γ
    have hIntegralEstimate := lintegral_norm_weightTransform_sq_le huZeroPos hTNonneg
    calc ∫⁻ t, ENNReal.ofReal (N t) ≤ ∫⁻ t, ENNReal.ofReal (3 * n) *
          (ENNReal.ofReal (‖weightTransform u0 T t‖ ^ 2) + ENNReal.ofReal (‖weightTransform u0 T (t + γ)‖ ^ 2) +
            ENNReal.ofReal (‖weightTransform u0 T (t - γ)‖ ^ 2)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (sum_sq_target_transform_le hψ huZeroPos hTNonneg t)
      _ = ENNReal.ofReal (3 * n) * ((∫⁻ t, ENNReal.ofReal (‖weightTransform u0 T t‖ ^ 2)) +
          (∫⁻ t, ENNReal.ofReal (‖weightTransform u0 T (t + γ)‖ ^ 2)) +
          ∫⁻ t, ENNReal.ofReal (‖weightTransform u0 T (t - γ)‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left (f := fun t => ENNReal.ofReal (‖weightTransform u0 T t‖ ^ 2) +
              ENNReal.ofReal (‖weightTransform u0 T (t + γ)‖ ^ 2))
              (hNormSqMeasurable.add (hNormSqMeasurable.comp (measurable_id.add_const γ))),
            lintegral_add_left hNormSqMeasurable]
      _ ≤ ENNReal.ofReal (3 * n) * (ENNReal.ofReal (8 * B) + ENNReal.ofReal (8 * B) +
          ENNReal.ofReal (8 * B)) := by
          rw [hIntegralShiftAdd, hIntegralShiftSub]
          gcongr
      _ = ENNReal.ofReal (72 * n * B) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have hLIntegralNNeTop : ∫⁻ t, ENNReal.ofReal (N t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLIntegralNBound
  have hWeightedLIntegralBound : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * N t) ≤
      ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * kernelBound) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * N t) ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
            ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (hNPointwiseBound t) (abs_nonneg (D.reLogDerivOnShiftedLine k δ t))
          linarith
      _ = ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
          ∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) * ENNReal.ofReal kernelBound := by
          gcongr
          exact hKernelEstimate k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hOutsideLIntegralBound : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
      (fun t => ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * N t)) t ≤
        ENNReal.ofReal (3 * n * (8 / r ^ 2) * kernelBound) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
          (fun t => ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * N t)) t ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [Set.indicator_apply]
          split_ifs with ht
          · rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left (hAwayBound t ht) (abs_nonneg (D.reLogDerivOnShiftedLine k δ t))
            linarith
          · exact zero_le
      _ = ENNReal.ofReal (3 * n * (8 / r ^ 2)) *
          ∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal kernelBound := by
          gcongr
          exact hKernelEstimate k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  refine ⟨?_, fun δ hδ hδ1 => ?_⟩
  ·
    set q : D.idx → ℝ → ℝ := fun k t => (D.weightedGroupCorrelation T k F F t).re with hqDef
    have hqc : ∀ k, Continuous (q k) := fun k =>
      Complex.continuous_re.comp (continuous_diagonal_of_continuous D T k hFc)
    set m : D.idx → ℝ → ℝ := fun k c => (analyticOrderNatAt (D.fn k) (1 / 2 + c * I) : ℝ)
      with hValMul
    set L : ℝ := ∑ k, ∑ c ∈ S, m k c * (Real.pi * q k (c + 0)) with hLDef3
    have hlim : Filter.Tendsto (fun δ : ℝ => ∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
      tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun c _ =>
        (tendsto_local_poisson_integral (h := fun s => q k (c + s))
          ((hqc k).comp (continuous_const.add continuous_id)) hr0).const_mul _
    have hEventuallyLtLAddOne := hlim.eventually (gt_mem_nhds (show L < L + 1 by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hEventuallyLtLAddOne
    obtain ⟨ε, hε, hEpsilonSpec⟩ := hEventuallyLtLAddOne
    refine ⟨min r (ε / 2), lt_min hr0 (half_pos hε), fun δ hδ hDeltaLeMin => ?_⟩
    have hδr : δ ≤ r := hDeltaLeMin.trans (min_le_left _ _)
    have hδ1 : δ ≤ 1 := hδr.trans hr1
    have hDistDeltaZeroLt : dist δ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      linarith [min_le_right r (ε / 2)]
    have hP := hEpsilonSpec hDistDeltaZeroLt hδ
    set E : ℝ := M * (72 * n * B) + 3 * n * (8 / r ^ 2) * kernelBound with hEEq2
    have hk : ∀ k, ∫ t, D.reLogDerivOnShiftedLine k δ t * q k t ≤
        (∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
          (∑ σ : G, ‖D.coef σ k‖) * E := by
      intro k
      have hCoefNormSumNonneg : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun σ _ => norm_nonneg _
      refine (integral_le_local_poisson_sum_add_error (S := S) (m := m k) hr0 hδ hδr hMNonneg hCoefNormSumNonneg hsep
        (continuous_spectral_weight D k hδ) (hqc k) hNContinuous hNNonneg (fun t => ?_) (fun c hc s hs => ?_)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hWeightedLIntegralBound k δ hδ hδ1)) hLIntegralNNeTop).trans ?_
      · exact (Complex.abs_re_le_norm _).trans (norm_diagonal_le_sum_norm_mul_sum_sq D T k F t)
      · exact (hMf k c δ s hδ (hδr.trans (hRadiusLower2 k c hc)) (hs.trans (hRadiusLower2 k c hc))).trans
          (hMfLeM k c hc)
      · have t1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hLIntegralNBound
        have t2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (hOutsideLIntegralBound k δ hδ hδ1)
        gcongr
        rw [hEEq2]
        gcongr
    have hL : L = Real.pi * ∑ c ∈ S,
        (correlationForm (D.weightedZeroMultiplicity c) (fun τ => truncFourier T (F τ) c)).re := by
      rw [hLDef3, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← order_sum_eq_correlationForm_re D T c F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hValMul, hqDef, add_zero]
      ring
    have hsum : D.explicitFormulaPairing T δ F ≤ (∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) + A * E := by
      calc D.explicitFormulaPairing T δ F = ∑ k, ∫ t, D.reLogDerivOnShiftedLine k δ t * q k t := rfl
        _ ≤ ∑ k, ((∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
            (∑ σ : G, ‖D.coef σ k‖) * E) := Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hA]; rfl
    have hE : A * E = A * (72 * n * M) * B + A * (24 * n * kernelBound / r ^ 2) := by
      rw [hEEq2]
      ring
    have f1 : 0 ≤ A * (24 * n * kernelBound / r ^ 2) * B := by positivity
    have f2 : 0 ≤ A * (72 * n * M) := by positivity
    have hFirstStep7 : 0 ≤ K * (60 * n * kernelBound) * (B + 1) := by positivity
    rw [← hL]
    nlinarith
  ·
    have hBSqAddFourLe : B ^ 2 + 4 ≤ 10 * B ^ 2 := by nlinarith only [hTwoThirdsLeB]
    have hLeConstantSum : D.weightedL2Energy T δ F ≤ ∑ _k : D.idx,
        ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * kernelBound) := by
      unfold LogDerivDecomposition.weightedL2Energy
      exact Finset.sum_le_sum fun k _ => hWeightedLIntegralBound k δ hδ hδ1
    have hConstantSumEq : ∑ _k : D.idx, ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * kernelBound) =
        ENNReal.ofReal (K * (3 * n * (2 * (B ^ 2 + 4)) * kernelBound)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hK0, hK,
        ENNReal.ofReal_natCast]
    have g1 : 0 ≤ (A * (72 * n * M + 24 * n * kernelBound / r ^ 2) + 1) * B ^ 2 :=
      mul_nonneg (by linarith only [hAMulSumNonneg]) (sq_nonneg B)
    have g2 : 0 ≤ n * kernelBound := mul_nonneg hnNonneg hKernelAux
    have hKernelTermLe : 3 * n * (2 * (B ^ 2 + 4)) * kernelBound ≤ 60 * n * kernelBound * B ^ 2 := by
      have e1 : 3 * n * (2 * (B ^ 2 + 4)) * kernelBound = (n * kernelBound) * (6 * (B ^ 2 + 4)) := by ring
      have e2 : 60 * n * kernelBound * B ^ 2 = (n * kernelBound) * (60 * B ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by linarith only [hBSqAddFourLe]) g2
    have hKMulKernelTermLe := mul_le_mul_of_nonneg_left hKernelTermLe hK0
    have e : (A * (72 * n * M + 24 * n * kernelBound / r ^ 2) + 1 + K * (60 * n * kernelBound)) * B ^ 2 =
        (A * (72 * n * M + 24 * n * kernelBound / r ^ 2) + 1) * B ^ 2 + K * (60 * n * kernelBound * B ^ 2) := by
      ring
    have hKMulTermLeTotal : K * (3 * n * (2 * (B ^ 2 + 4)) * kernelBound) ≤
        (A * (72 * n * M + 24 * n * kernelBound / r ^ 2) + 1 + K * (60 * n * kernelBound)) * B ^ 2 := by
      rw [e]
      linarith only [g1, hKMulKernelTermLe]
    exact (hLeConstantSum.trans_eq hConstantSumEq).trans (ENNReal.ofReal_le_ofReal hKMulTermLeTotal)

end ZetaTheory.SpectralPositivity
