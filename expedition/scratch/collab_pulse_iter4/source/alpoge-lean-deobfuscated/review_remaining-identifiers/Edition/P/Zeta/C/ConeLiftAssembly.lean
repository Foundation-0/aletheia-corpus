/- Reading edition
Gathers power inequalities, sign cases, a log-cardinality bound and norm bounds for
weighted families, then assembles a cone-based lift relation for the digit-shift
construction.
-/

module

public import P.Zeta.W.WindowLiftAndScaleCoarsening
public import P.Zeta.C.ConeAssemblyWindowBounds
public import P.Zeta.F.FilterModularShiftDomination
public import P.Zeta.F.FilterParameterMonotonicity
public import P.Zeta.S.StackedFamilyFilteredBounds
public import P.Zeta.F.FoldAndEncodingBoundedApproximation
public import P.Zeta.G.GridLiftAndFamilyNormLemmas
public import P.Zeta.A.ActionBalanceAndSaturation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ConeAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem theta_pow_five_le_rpow {Θ T : ℝ} (hΘ : 1 ≤ Θ) (h : Θ ^ 10000 ≤ T) : Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ 10000 := by positivity
  have e : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
    rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul (by linarith),
      show ((10000 : ℕ) : ℝ) * (1 / 2000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← e]
  exact Real.rpow_le_rpow h0 h (by norm_num)

theorem cubic_product_le_pow_five {Θ : ℝ} (hΘ : 4 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have b1 : Θ + 1 ≤ 2 * Θ := by linarith
  have b2 : 1 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
  have hThetaNonneg12 : 0 ≤ Θ := by linarith
  calc Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
    _ = 4 * Θ ^ 4 := by ring
    _ ≤ Θ * Θ ^ 4 := by gcongr
    _ = Θ ^ 5 := by ring

theorem node_weight_le_four (v : IntegralProjectivePoint) : (nodeWeight v : ℝ) ≤ 4 := by
  cases v with
  | none => simp [nodeWeight]
  | some a => simp [nodeWeight]; norm_num

theorem sign_index_cases (i : Fin 3) :
    nodeChoices i = some (-1) ∨ nodeChoices i = some (-2) ∨ nodeChoices i = none := by
  fin_cases i <;> simp [nodeChoices]

theorem log_card_le_sq {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (hinj : Function.Injective (gridLiftInt 𝓔 N))
    {radius9 Θ : ℝ} (hEntryBound14 : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (hLogBound28 : Real.log radius9 ≤ Θ ^ 2) (hΘ : 4 ≤ Θ)
    (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) :
    Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ (2 * Θ ^ 2) ^ 2 := by
  set scaleMax : ℝ := max radius9 1 with hAct
  have h1 : (1 : ℝ) ≤ scaleMax := le_max_right _ _
  have hc := ZetaTheory.GridFamilyBounds.card_le_of_injective_bounded_coordinates 𝓔 hinj (radius9 := scaleMax) (fun x α => (hEntryBound14 x α).trans (le_max_left _ _))
    (by linarith)
  have hLogStripLeThetaSq : Real.log scaleMax ≤ Θ ^ 2 := by
    rcases le_total radius9 1 with h | h
    · rw [hAct, max_eq_right h, Real.log_one]; positivity
    · rw [hAct, max_eq_left h]; exact hLogBound28
  have hLogThreeLe : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hLogLe : Real.log (2 * scaleMax + 1) ≤ 2 + Θ ^ 2 := by
    have a : Real.log (2 * scaleMax + 1) ≤ Real.log (3 * scaleMax) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at a
    linarith
  have hpos : 0 ≤ Real.log (2 * scaleMax + 1) := Real.log_nonneg (by linarith)
  have hKappaMLe2 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hThetaPolyLe : Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ (2 * Θ ^ 2) ^ 2 := by
    have b1 : Θ + 1 ≤ 2 * Θ := by linarith
    have b2 : 2 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have hThetaNonneg12 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
      _ = (2 * Θ ^ 2) ^ 2 := by ring
  have hlc : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * scaleMax + 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (weightedSimplex 𝓔 N)) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have := Real.log_le_log (by exact_mod_cast h0) hc
      rw [Real.log_pow] at this
      push_cast at this
      exact this
  calc Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * scaleMax + 1) := hlc
    _ ≤ Θ * (Θ + 1) * (2 + Θ ^ 2) := mul_le_mul hKappaMLe2 hLogLe hpos (by positivity)
    _ ≤ (2 * Θ ^ 2) ^ 2 := hThetaPolyLe

theorem normFromZero_weighted_le {w : ZeroEstimates.Setup2} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ))
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) {radius9 Θ : ℝ} (hEntryBound14 : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9)
    (hLogBound28 : Real.log radius9 ≤ Θ ^ 2) (hΘ : 4 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (v : IntegralProjectivePoint)
    (X : SampleDomain → weightedSimplex 𝓔 N) (hX : Uniform2 X) :
    norm2 ((filterFamily (w := w) m v (gridLiftInt 𝓔 N)).Y X) ≤ 2 * Θ ^ 3 := by
  refine (ZetaTheory.GridFamilyBounds.norm_node_table_eval_bound v (gridLiftInt 𝓔 N) X hX).trans ?_
  have hs : √(Real.log (Fintype.card (weightedSimplex 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * Θ ^ 2 by positivity)]
    exact Real.sqrt_le_sqrt (log_card_le_sq 𝓔 hinj hEntryBound14 hLogBound28 hΘ hκ hm)
  calc (m : ℝ) * √(Real.log (Fintype.card (weightedSimplex 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
        mul_le_mul hm hs (Real.sqrt_nonneg _) (by linarith)
    _ = 2 * Θ ^ 3 := by ring

theorem cutOut_combined_norm_le {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 1 ≤ (ϖ : ℝ)) (R : ℕ) (θ : ℝ≥0)
    (z : IntegralProjectivePoint → StructuralData w Γ) {F : ℝ} (hF : 0 ≤ F) (hz : ∀ v (X : SampleDomain → Γ), Uniform2 X → norm2 ((z v).Y X) ≤ F) :
    TransferCertificate.familyNorm (TransferCertificate.cutOutInWeight θ (combineNodes ϖ R z)) ≤ 12 * F + 72 := by
  by_cases hX : ∃ X : SampleDomain → Γ, Uniform2 X
  · obtain ⟨X, hBox⟩ := hX
    rw [TransferCertificate.unselectedFactor_eq_normFromZero _ X hBox]
    have hVarpiPos : 0 < ϖ := by rw [← NNReal.coe_pos]; linarith
    have h1 := ZetaTheory.GridFamilyBounds.norm_cut_out_in_weight_le (w := w) θ hBox.1 ((combineNodes ϖ R z).fix X hBox)
    have h2 := ZetaTheory.GridFamilyBounds.norm_combined_family_eval_le hVarpiPos R z hz X hBox
    have h3 : 2 / (ϖ : ℝ) ≤ 2 := div_le_self (by norm_num) hϖ
    have h4 : 22 / (ϖ : ℝ) ≤ 22 := div_le_self (by norm_num) hϖ
    exact h1.trans (by linarith)
  · unfold TransferCertificate.familyNorm
    rw [dif_neg hX]
    linarith

end ZetaTheory.Filter.ConeAssembly

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem cone_digitShift_le (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : InfiniteDepthScaling, ScaleBounds7 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], isModuliDominated ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, radius9 * (g.β * sc.T) ^ c ≤ Q' i) →
    ∀ K : ∀ i, w.VanishingWeights sc' (Q' i) (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))),
      Le (shiftModVector (𝓔 := 𝓔) (N := N) (Q := Q') 1) (windowFamily (κ := κ) ϖ R' K) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (Θ ^ C * PrimePowerApproximation.lowDigitSum sc 5) ∧
        TransferCertificate.familyNorm (windowFamily (κ := κ) ϖ R' K) ≤ Θ ^ C ∧ TransferCertificate.familyNorm (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) ≤ Θ ^ C := by
  obtain ⟨c0, h0⟩ := shiftModVector_le_at_node
  obtain ⟨ch, hh⟩ := ZetaTheory.Filter.FilteredShiftedBounds.exists_filtered_shifted_family
  refine ⟨8, c0 + ch + 10000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hEntryBound14 hLogBound R hR1 hSqBound R' hOneLeScale hRBound sc' hEPrime hω hT hG hn
    Q' _ hBoundAll2 hLogTheta hQAll K
  have hΘ : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappaLe
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hThetaPowLeT : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) hS.baseLe2
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) hS.baseLe2
  have h250LeT : (250 : ℝ) ≤ sc.T := by nlinarith
  have hβ : sc.T ^ (c0 + ch + 10000) ≤ g.β := hE.width_params_exist.2.2.2.1
  have hTSqLePow : sc.T ^ 2 ≤ sc.T ^ (c0 + ch + 10000) := pow_le_pow_right₀ hOneLeT (by omega)
  have hBetaLe : (2 / 5 : ℝ) * g.β ≤ ϖ := by
    rw [hS.varpiEq]
    have := le_mul_of_one_le_right g.betaPos.le
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.etaPos.le))
    linarith
  have hHundredTLe : 100 * sc.T ≤ (ϖ : ℝ) := by
    have : 250 * sc.T ≤ sc.T ^ 2 := by rw [sq]; nlinarith
    linarith
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hVarpiPos3 : 0 < ϖ := by rw [← NNReal.coe_pos]; exact hVarpiPos
  have hOneLeVarpi : (1 : ℝ) ≤ ϖ := by linarith
  have hDigitSumEq : ∀ k, PrimePowerApproximation.lowDigitSum sc' k = PrimePowerApproximation.lowDigitSum sc k := fun k => by unfold PrimePowerApproximation.lowDigitSum; rw [hT]
  have hOneLeBetaT : 1 ≤ g.β * sc.T := hE.one_le_beta_mul_T
  have hKappaMLe2 : (κ : ℝ) * (m + 1) * (1 + Real.log radius9) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
    rw [hT]
    have a0 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
    have a2 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
    calc (κ : ℝ) * (m + 1) * (1 + Real.log radius9) ≤ κ * (m + 1) * (1 + Θ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) a0
      _ ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ Θ ^ 5 := ConeAssembly.cubic_product_le_pow_five (by linarith)
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := ConeAssembly.theta_pow_five_le_rpow hOneLeTheta hThetaPowLeT
  have hQPrimeBound2 : isModuliDominated ((g.β * sc'.T) ^ c0) Q' := by
    rw [hT]; exact hBoundAll2.mono (pow_le_pow_right₀ hOneLeBetaT (by omega))
  have hLogQLe : ∀ i, Real.log (Q' i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by rw [hT]; exact hLogTheta i
  have hb : |((1 : ℤ) : ℝ)| * radius9 * (g.β * sc'.T) ^ c0 ≤ Q' (Fin.last m) := by
    rw [hT, Int.cast_one, abs_one, one_mul]
    have hq := hQAll (Fin.last m)
    rcases le_total 0 radius9 with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT (by omega)) h) hq
    · nlinarith [pow_nonneg (show (0 : ℝ) ≤ g.β * sc.T by linarith) c0,
        (Nat.cast_nonneg (Q' (Fin.last m)) : (0 : ℝ) ≤ (Q' (Fin.last m) : ℝ))]
  have hLeAll : ∀ i : Fin 3, Le (shiftModVector (𝓔 := 𝓔) (N := N) (Q := Q') 1)
      (StructuralData.smul (nodeWeight (nodeChoices i)) (placeModFamily (κ := κ) K (nodeChoices i)))
      (StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt 𝓔 N))) (4 * PrimePowerApproximation.lowDigitSum sc 5) := by
    intro i
    have h := h0 w sc' g (hEPrime.mono (by omega)) 𝓔 radius9 hEntryBound14 hKappaMLe2 Q' hQPrimeBound2 hLogQLe 1 hb sc'.n
      (scaleWindow g i₀ kl logTwoSteps) K (nodeChoices i) (ConeAssembly.sign_index_cases i)
    rw [hDigitSumEq] at h
    exact Le.of_le2 (TransferCertificate.le_smul h _)
      (mul_le_mul_of_nonneg_right (ConeAssembly.node_weight_le_four _) (errNonneg sc 5))
  have hξ : ∀ i : Fin 3, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight (nodeChoices i)) (placeModFamily (κ := κ) K (nodeChoices i))) (R' / ϖ)
      (PrimePowerApproximation.lowDigitSum sc 2) := by
    intro i
    have h := hh w sc' g (hEPrime.mono (by omega)) Θ hΘ
      (by rw [hT]; exact le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) hS.baseLe2)
      κ m hS.one_le_m3 hm hκ ϖ R' (by rw [hT]; linarith) (by rw [hG]; exact hOneLeScale) Q' _ K (nodeChoices i)
    rwa [hDigitSumEq] at h
  have hy : ∀ i : Fin 3, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt 𝓔 N)))
      (R / ϖ) (PrimePowerApproximation.lowDigitSum sc 2) := by
    intro i
    have h := ZetaTheory.ImportedBelow.approx_bounded_of_param_bounds (w := w) (by omega) hS hinj hEntryBound14 hLogBound hR1 hVarpiPos hT (nodeChoices i)
    rwa [hDigitSumEq] at h
  have hTransfer := TransferCertificate.saturated_le_of_le three_injective ZetaTheory.GridFamilyBounds.admissible_zero_one_two_at_infinity2 (by norm_num) hVarpiPos3
    (ξ := fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (placeModFamily (κ := κ) K (nodeChoices i)))
    (y := fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt 𝓔 N))) hLeAll hξ hy
  have hfin := TransferCertificate.le_smoothing (TransferCertificate.le_smul hTransfer 3) (5 * m)
  have hδ : ((3 : ℝ≥0) : ℝ) * (4 * PrimePowerApproximation.lowDigitSum sc 5 + 20 * PrimePowerApproximation.lowDigitSum sc 2 + 100 / (ϖ : ℝ)) ≤
      Θ ^ 8 * PrimePowerApproximation.lowDigitSum sc 5 := by
    have e2 : PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 5 :=
      ((low_digit_sum_le_succ sc 2).trans (low_digit_sum_le_succ sc 3)).trans (low_digit_sum_le_succ sc 4)
    have e0 := errNonneg sc 5
    have einv : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
      unfold PrimePowerApproximation.lowDigitSum
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hDivLe : 100 / (ϖ : ℝ) ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ hVarpiPos hTPos]; linarith
    have h75LeTheta : (75 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ hOneLeTheta (by norm_num))
    push_cast
    nlinarith
  have hComparison9 : Le (shiftModVector (𝓔 := 𝓔) (N := N) (Q := Q') 1) (windowFamily (κ := κ) ϖ R' K) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
      (Θ ^ 8 * PrimePowerApproximation.lowDigitSum sc 5) := Le.of_le2 hfin hδ
  have hOneLeThetaFive : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ hOneLeTheta
  have hHundredCubeLe : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have hThetaSplit : Θ ^ 8 = Θ ^ 3 * Θ ^ 5 := by ring
  have hThetaCubeLeFifth : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hk := mul_le_mul_of_nonneg_right hHundredCubeLe (by positivity : (0 : ℝ) ≤ Θ ^ 5)
  have hUnselectedLe2 : TransferCertificate.familyNorm (windowFamily (κ := κ) ϖ R' K) ≤ Θ ^ 8 := by
    refine (ConeAssembly.cutOut_combined_norm_le hOneLeVarpi R' (5 * m) (fun v => placeModFamily (κ := κ) K v) (F := Θ ^ 5)
      (by positivity) (fun v X hX => ConeAssembly.window_stack_bound hS hEPrime.prime_power_scale_of_bounds hn K v X hX)).trans ?_
    rw [hThetaSplit]; norm_num at hk; linarith
  have hUnselectedLe : TransferCertificate.familyNorm (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) ≤ Θ ^ 8 := by
    refine (ConeAssembly.cutOut_combined_norm_le hOneLeVarpi R (5 * m) (fun v => filterFamily (w := w) m v (gridLiftInt 𝓔 N))
      (F := 2 * Θ ^ 3) (by positivity)
      (fun v X hX => ConeAssembly.normFromZero_weighted_le 𝓔 hinj hEntryBound14 hLogBound (by linarith) hκ hm v X hX)).trans ?_
    rw [hThetaSplit]; norm_num at hk; linarith
  exact ⟨hComparison9, hUnselectedLe2, hUnselectedLe⟩

end ZetaTheory.Filter
