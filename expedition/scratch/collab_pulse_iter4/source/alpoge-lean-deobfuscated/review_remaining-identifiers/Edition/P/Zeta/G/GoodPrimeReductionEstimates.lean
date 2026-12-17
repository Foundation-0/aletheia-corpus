/- Reading edition
Collects level bounds, truncation of bounded scaled elements and injectivity of small
integers in algebraic closures, then bounds reductions at most good primes by summed
distances plus error terms.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.ProjectiveNodeLevels
import P.Zeta.L.LiftedFiberLimitDistance
import P.ZeroEstimates.R.RationalBoxSumAndReductionBounds
import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.D.DenseCorePushforwardTransport
import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ReductionEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

namespace GoodPrimeReduction

theorem six_div_le_level_two (sc : InfiniteDepthScaling) {t : ℝ} (ht : sc.T ≤ t) : 6 / t ≤ PrimePowerApproximation.lowDigitSum sc 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ ((1 : ℝ) / 9) with hsDef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hTPos _
  have hSNinthEqT : s ^ (9 : ℕ) = sc.T := by
    rw [hsDef, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hDigitSumEq : PrimePowerApproximation.lowDigitSum sc 2 = s⁻¹ := by
    rw [PrimePowerApproximation.lowDigitSum, Real.rpow_neg hTPos.le, hsDef]
    norm_num
  have hThreeHalvesLeS : (3 / 2 : ℝ) ≤ s := by
    by_contra h
    push_neg at h
    have hTenPowNineLe : s ^ (9 : ℕ) < (3 / 2 : ℝ) ^ (9 : ℕ) := pow_lt_pow_left₀ h hs0.le (by norm_num)
    rw [hSNinthEqT] at hTenPowNineLe
    norm_num at hTenPowNineLe
    linarith
  have hSixLeSPowEight : (6 : ℝ) ≤ s ^ (8 : ℕ) := by
    have hThreeHalvesPowLe : (3 / 2 : ℝ) ^ (8 : ℕ) ≤ s ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) hThreeHalvesLeS 8
    norm_num at hThreeHalvesPowLe
    linarith
  have hScalarCondition : 0 < t := by linarith
  rw [hDigitSumEq, div_le_iff₀ hScalarCondition]
  have h1 : s ^ (8 : ℕ) = s⁻¹ * s ^ (9 : ℕ) := by
    field_simp
  have h2 : s⁻¹ * s ^ (9 : ℕ) ≤ s⁻¹ * t := mul_le_mul_of_nonneg_left (by rw [hSNinthEqT]; exact ht) (inv_nonneg.2 hs0.le)
  linarith

theorem truncate_smul_of_bounded {A : ArithmeticModel} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : IsBoundedBy u (R / t)) : (t • u).truncate2 (R : ℝ≥0) = t • u := by
  have hScalarCondition : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply Filtration2.ext
  funext a
  rw [Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ hScalarCondition, neg_mul, div_mul_cancel₀ _ hScalarCondition.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) hScalarCondition

theorem int_eq_of_cast_eq_small {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {a b : ℤ} (ha0 : 0 ≤ a) (hALeTwo3 : a ≤ 2)
    (hNonneg6 : 0 ≤ b) (hb2 : b ≤ 2) (h : ((a : ℤ) : algClosureZMod P) = ((b : ℤ) : algClosureZMod P)) : a = b := by
  have e : ∀ c : ℤ, ((c : ℤ) : algClosureZMod P) = algebraMap (ZMod (P : ℕ)) (algClosureZMod P) (c : ZMod (P : ℕ)) :=
    fun c => (map_intCast _ c).symm
  rw [e a, e b] at h
  have h' := (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (P : ℕ)).1 h'
  have hz : b - a = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hd ?_
    have : |b - a| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hSevenLePrimeCast : (7 : ℤ) ≤ (P : ℕ) := by exact_mod_cast h7
    linarith
  linarith

end GoodPrimeReduction

open GoodPrimeReduction

open Classical in
theorem exists_reduction_dist_bound : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (t : ℝ≥0) (R : ℕ), sc.T ≤ t → (t : ℝ) ≤ g.β * sc.T → (t : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ {Γ : Type} [Fintype Γ] (z : Fin 3 → StructuralData w Γ) {o : ℝ}, 0 ≤ o → o ≤ 1 → (∀ i, TransferCertificate.HasUniformBoundedApproximation (z i) (R / t) o) →
    ∀ {D : ℝ}, (∀ i, TransferCertificate.HasUniformPathApproximation (z i) (R / t) D o) → D ≤ sc.G ^ 20 →
    ∀ X : SampleDomain → Γ, Uniform2 X → sc.ω.ForMostGoodPrimes (1 / 16) fun P => 7 ≤ (P : ℕ) →
      ∀ (y : Fin 3 → (w.core P).W'.M.F) (z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F),
        (∀ i, (y i).mean2 = 0) →
        z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 0 → z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 1 →
        z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 2 →
        dist (w.A.restrictValue P ((TransferCertificate.averagedStructuralData three_injective (1, 0) t R z).Y X))
          ((w.core P).shiftIncrement ((3 * t)⁻¹ • fibreInterp (P : ℕ) {((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))),
            ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ))))} z' OnePoint.infty)) ≤
          ∑ i, dist (w.A.restrictValue P ((z i).Y X)) ((w.core P).shiftIncrement (y i)) + 2 * o + PrimePowerApproximation.lowDigitSum sc 2 := by
  classical
  refine ⟨460, ?_⟩
  intro w sc g hE t R hTLeT hRBound hTReal hRG Γ _ z o hONonneg hOLeOne hZStep D hDV hGEq X hX
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  have hGPos : (0 : ℝ) < sc.G := by linarith
  have hScalarCondition : (0 : ℝ) < t := by linarith
  have hTNNRealPos : (0 : ℝ≥0) < t := by exact_mod_cast hScalarCondition
  have htLeGSq : (t : ℝ) ≤ sc.G ^ 2 := by
    have h1 : (t : ℝ) * sc.G ^ 2 ≤ sc.G ^ 2 * sc.G ^ 2 := by
      have := hTReal.trans hRG
      nlinarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hz : ∀ i, w.PathApproximation ((z i).Y X) (R / t) D o := fun i => hDV i X hX
  choose u hu hud using hz
  have hr : ∀ i, ∃ y' : w.A.M.F, w.A.isFiniteBasic y' ∧ GridBounded y' 1 (t * (R / t) + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u i) ≤ 2 * 1 := by
    intro i
    obtain ⟨y', h1, h2, h3, h4, -, -, -⟩ :=
      AdditionLaw.exists_grid_rat_below w.additionLawsExistIff ((hu i).smul w.additionLawsExistIff t) one_pos
    exact ⟨y', h1, h2, h3, h4⟩
  choose vectors hfin hLocal40 hD hdu using hr
  have htMulDiv : (t : ℝ) * (R / t) = R := by field_simp
  have hGradedBound : ∀ i, LocalModels.IsIntegerStep (vectors i) (R + 2) := by
    intro i
    obtain ⟨m1, hWitnessLower, hWitnessUpper⟩ := hLocal40 i
    rw [htMulDiv] at hWitnessLower hWitnessUpper
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · convert hWitnessLower using 2
      push_cast
      ring
    · apply hWitnessUpper
      push_cast
      linarith
  have hDistToScaledY : ∀ i, dist (vectors i) (t • (z i).Y X) ≤ t * o + 2 := by
    intro i
    calc dist (vectors i) (t • (z i).Y X) ≤ dist (vectors i) (t • u i) + dist (t • u i) (t • (z i).Y X) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
          exact add_le_add (hdu i) (mul_le_mul_of_nonneg_left (hud i) t.2)
      _ = t * o + 2 := by ring
  have hNormalizeTruncDist : ∀ i, dist (LocalModels.normalizeTrunc R (t • (z i).Y X)) (vectors i) ≤ t * o + 3 := by
    intro i
    set x := t • (z i).Y X with hx
    have e1 : dist (x.truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R x) ≤ 1 := by
      have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (x.truncate2 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have hTruncateSmulEq : (t • u i).truncate2 (R : ℝ≥0) = t • u i := truncate_smul_of_bounded hTNNRealPos (hu i).range
    have e2 : dist (x.truncate2 (R : ℝ≥0)) (t • u i) ≤ t * o := by
      calc dist (x.truncate2 (R : ℝ≥0)) (t • u i) = dist (x.truncate2 (R : ℝ≥0)) ((t • u i).truncate2 (R : ℝ≥0)) := by
            rw [hTruncateSmulEq]
        _ ≤ dist x (t • u i) := by simpa using (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul x (t • u i)
        _ = t * dist ((z i).Y X) (u i) := by rw [hx, AuxiliaryTheory.MetricCone.dist_smul_smul]
        _ ≤ t * o := by rw [dist_comm]; exact mul_le_mul_of_nonneg_left (hud i) t.2
    have hNormTruncDistLeOne : dist (LocalModels.normalizeTrunc R x) (x.truncate2 (R : ℝ≥0)) ≤ 1 := by rw [dist_comm]; exact e1
    have hSmulDistLeTwo : dist (t • u i) (vectors i) ≤ 2 * 1 := by rw [dist_comm]; exact hdu i
    have hDistTriangle := dist_triangle4 (LocalModels.normalizeTrunc R x) (x.truncate2 (R : ℝ≥0)) (t • u i) (vectors i)
    linarith
  have hcop : IsCoprime (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 := isCoprime_one_left
  have hCoeffPairIdentity : ∀ v, TransferCertificate.chartMatrix ((![0, 1, 2] : Fin 3 → ℤ) v) 0 0 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 +
      TransferCertificate.chartMatrix ((![0, 1, 2] : Fin 3 → ℤ) v) 0 1 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 ≠ 0 := by
    intro v
    simp [TransferCertificate.chartMatrix]
  set E := gradedDataOfIntegralMatrices (fun v => TransferCertificate.chartMatrix ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => TransferCertificate.det_chart_matrix _)
    (TransferCertificate.pairwise_chart_det_ne_zero three_injective) vectors (R + 2) hGradedBound with hEEq
  have hDiscriminantSpec : E.IsAdapted (intPairToRat ((1 : ℤ), (0 : ℤ))) :=
    isAdapted_of_coprime_off_rows (fun v => TransferCertificate.det_chart_matrix _) (TransferCertificate.pairwise_chart_det_ne_zero three_injective) hcop hCoeffPairIdentity vectors (R + 2) hGradedBound
  have hDiscriminantNeZero : intPairToRat ((1 : ℤ), (0 : ℤ)) ≠ 0 := hDiscriminantSpec.1
  have hF : E.supportFiltration.eval2 (intPairToRat ((1 : ℤ), (0 : ℤ))) = E.eval2 (intPairToRat ((1 : ℤ), (0 : ℤ))) := LocalModels.Data2.supportFiltration_eval_of_adapted E hDiscriminantSpec
  set standardEnv := TransferCertificate.truncatedChartData three_injective t R z X with hENonneg
  have hEnvComparison := LocalModels.dist_supportFiltration_eval_le standardEnv E rfl (intPairToRat ((1 : ℤ), (0 : ℤ))) hDiscriminantNeZero
  have hEnvDistSumLe : ∑ v, dist (standardEnv.z v) (E.z v) ≤ 3 * (t * o + 3) := by
    calc ∑ v, dist (standardEnv.z v) (E.z v) ≤ ∑ _v : Fin 3, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => hNormalizeTruncDist v
      _ = 3 * (t * o + 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  set S : ℝ := sc.G ^ 23 with hS
  have hHundredLeG : (100 : ℝ) ≤ sc.G := by linarith
  have hGLeS : sc.G ≤ S := le_self_pow₀ hOneLeG (by norm_num)
  have hGFifthLeS : sc.G ^ 5 ≤ S := pow_le_pow_right₀ hOneLeG (by norm_num)
  have hThreeGPowLeS : 3 * sc.G ^ 22 ≤ S := by
    have : sc.G ^ 23 = sc.G * sc.G ^ 22 := by ring
    rw [hS, this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hHundredLeS : (100 : ℝ) ≤ S := hHundredLeG.trans hGLeS
  have hInvSLeSixteenth : 1 / S ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hH : ∀ v, matrixHeight (TransferCertificate.chartMatrix ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold matrixHeight
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨i, j⟩
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [TransferCertificate.chartMatrix]
  have hLogTwoLeS : Real.log ((2 : ℕ) : ℝ) ≤ S := by
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    linarith
  have hρ : ((3 : ℕ) : ℝ) * ((R + 2 : ℕ) : ℝ) ≤ S := by
    push_cast
    have hG4One : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hOneLeG
    have hTenPowNineLe : 9 * sc.G ^ 4 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hB : ∑ v, w.d.D (vectors v) ≤ S := by
    have hDegreeLeGPow : ∀ v, w.d.D (vectors v) ≤ sc.G ^ 22 := by
      intro v
      refine (hD v).trans ?_
      rcases le_total D 0 with hD0 | hD0
      · have : (t : ℝ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2 hD0
        have : (0 : ℝ) ≤ sc.G ^ 22 := by positivity
        linarith
      · have : sc.G ^ 22 = sc.G ^ 2 * sc.G ^ 20 := by ring
        rw [this]
        exact mul_le_mul htLeGSq hGEq hD0 (by positivity)
    calc ∑ v, w.d.D (vectors v) ≤ ∑ _v : Fin 3, sc.G ^ 22 := Finset.sum_le_sum fun v _ => hDegreeLeGPow v
      _ = 3 * sc.G ^ 22 := by simp
      _ ≤ S := hThreeGPowLeS
  have hΛ : S ^ 20 ≤ sc.ω.Λ := by
    have : S ^ 20 = sc.G ^ 460 := by rw [hS, ← pow_mul]
    rw [this]
    exact hE.lambdaLe
  have hOmegaAux := ZetaTheory.WeightedStepFiberCompatibility.UniformProfileFilter.lifted_fiber_limit_dist_le w.additionLawsExistIff sc.ω hHundredLeS hInvSLeSixteenth
    (fun v => TransferCertificate.chartMatrix ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => TransferCertificate.det_chart_matrix _) (TransferCertificate.pairwise_chart_det_ne_zero three_injective) hH hcop
    (by norm_num) hLogTwoLeS vectors hGradedBound hfin hρ hB hΛ
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hOmegaAux le_rfl ?_
  intro P _ hQ h7 y z' hy0 hYAux hZPrimeAux hz2
  set nd : Fin 3 → OnePoint (algClosureZMod P) := fun v => ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))
    with hnd
  have hNdInj3 : Function.Injective nd := by
    intro a b hab
    have h := OnePoint.coe_injective hab
    have hν : ∀ v : Fin 3, 0 ≤ (![0, 1, 2] : Fin 3 → ℤ) v ∧ (![0, 1, 2] : Fin 3 → ℤ) v ≤ 2 := by
      intro v; fin_cases v <;> simp
    exact three_injective (int_eq_of_cast_eq_small h7 (hν a).1 (hν a).2 (hν b).1 (hν b).2 h)
  have hNodeEvalZero : ∀ v, evalFirstRow (TransferCertificate.chartMatrix ((![0, 1, 2] : Fin 3 → ℤ) v)) (LocalModels.point2 (nd v)) = 0 := by
    intro v
    simp [evalFirstRow, TransferCertificate.chartMatrix, LocalModels.point2, nd]
  have hs' : (OnePoint.infty : OnePoint (algClosureZMod P)) ∉ Set.range nd := by
    rintro ⟨v, hCoeEqInfty⟩
    exact OnePoint.coe_ne_infty _ hCoeEqInfty
  have hInftyCoordEq : (LocalModels.point2 (OnePoint.infty : OnePoint (algClosureZMod P))).1 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 : ℤ) : algClosureZMod P) =
      (LocalModels.point2 (OnePoint.infty : OnePoint (algClosureZMod P))).2 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 : ℤ) : algClosureZMod P) := by
    simp [LocalModels.point2]
  have key := hQ nd hNdInj3 hNodeEvalZero OnePoint.infty hs' hInftyCoordEq
    (fun s => (w.core P).shiftIncrement (z' (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s)))
  have hNodeEmbeddingEq : ∀ v, nd v = AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)
      ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := by
    intro v
    simp [AuxiliaryTheory.PrimeCoordinates.embed2, nd]
  have hNodeShiftEq : ∀ v, (w.core P).shiftIncrement (z' (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) (nd v))) =
      t • (w.core P).shiftIncrement (y v) := by
    intro v
    rw [hNodeEmbeddingEq v, Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective, ← Core.pushforward_smul]
    congr 1
    fin_cases v
    · simpa using hYAux
    · simpa using hZPrimeAux
    · simpa using hz2
  have hC : (({((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
      ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} : Finset (OnePoint (ZMod (P : ℕ)))).map
        (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ))) = Finset.univ.image nd := by
    ext x
    simp only [Finset.map_insert, Finset.map_singleton, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero]
    have e0 : AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) ((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 0 := by
      rw [hNodeEmbeddingEq 0]
      have h0 : ((![0, 1, 2] : Fin 3 → ℤ) 0) = 0 := rfl
      rw [h0, Int.cast_zero]
    have e1 : AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 1 := by
      rw [hNodeEmbeddingEq 1]
      have h1 : ((![0, 1, 2] : Fin 3 → ℤ) 1) = 1 := rfl
      rw [h1, Int.cast_one]
    have e2 : AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 2 := by
      rw [hNodeEmbeddingEq 2]
      have h2 : ((![0, 1, 2] : Fin 3 → ℤ) 2) = 2 := rfl
      rw [h2, Int.cast_ofNat]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [e0, e1, e2]
    tauto
  have hInterpShiftEq : (w.core P).shiftIncrement (fibreInterp (P : ℕ) {((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
        ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} z'
        OnePoint.infty) =
      supportFiberLimit (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).shiftIncrement (z' (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s))) OnePoint.infty := by
    rw [← hC]
    unfold fibreInterp Core.shiftIncrement
    rw [supportFiberLimit_map]
    rfl
  have hY : (TransferCertificate.averagedStructuralData three_injective (1, 0) t R z).Y X = (3 * t)⁻¹ • (standardEnv.supportFiltration.eval2 (intPairToRat ((1 : ℤ), (0 : ℤ)))).center2 := by
    show (((3 : ℕ) : ℝ≥0) * t)⁻¹ • _ = _
    rw [Nat.cast_ofNat]
    rfl
  rw [hY, ArithmeticModel.reduce_smul, Core.pushforward_smul, AuxiliaryTheory.MetricCone.dist_smul_smul, hInterpShiftEq]
  have hA1 : dist (w.A.restrictValue P (standardEnv.supportFiltration.eval2 (intPairToRat ((1 : ℤ), (0 : ℤ)))).center2) (w.A.restrictValue P (E.eval2 (intPairToRat ((1 : ℤ), (0 : ℤ)))).center2)
      ≤ 3 * (t * o + 3) := by
    refine (lipschitz_reduce P _ _).trans ((Filtration2.dist_truncation_le hm _ _).trans ?_)
    rw [← hF]
    exact hEnvComparison.trans hEnvDistSumLe
  have hReducedDistSumLe : ∑ v, dist (w.A.restrictValue P (vectors v))
      ((w.core P).shiftIncrement (z' (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) (nd v)))) ≤
      ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.restrictValue P ((z v).Y X)) ((w.core P).shiftIncrement (y v))) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hNodeShiftEq v]
    calc dist (w.A.restrictValue P (vectors v)) (t • (w.core P).shiftIncrement (y v))
        ≤ dist (w.A.restrictValue P (vectors v)) (w.A.restrictValue P (t • (z v).Y X)) +
          dist (w.A.restrictValue P (t • (z v).Y X)) (t • (w.core P).shiftIncrement (y v)) := dist_triangle _ _ _
      _ ≤ (t * o + 2) + t * dist (w.A.restrictValue P ((z v).Y X)) ((w.core P).shiftIncrement (y v)) := by
          refine add_le_add ((lipschitz_reduce P _ _).trans (hDistToScaledY v)) (le_of_eq ?_)
          rw [ArithmeticModel.reduce_smul, AuxiliaryTheory.MetricCone.dist_smul_smul]
  have hShiftSumZero : ∑ v, ((w.core P).shiftIncrement (z' (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) (nd v)))).mean2 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hNodeShiftEq v, Filtration2.degree_smul, ((w.core P).measure_first_moment_pushforward (y v)).2, hy0 v, mul_zero]
  rw [hShiftSumZero, abs_zero, add_zero] at key
  have hK := hA1
  set A₀ := ∑ i, dist (w.A.restrictValue P ((z i).Y X)) ((w.core P).shiftIncrement (y i)) with hA₀
  have hAZeroNonneg : 0 ≤ A₀ := Finset.sum_nonneg fun i _ => dist_nonneg
  have hDistBoundSumEq : ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.restrictValue P ((z v).Y X)) ((w.core P).shiftIncrement (y v))) =
      3 * (t * o + 2) + t * A₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have hReducedEnvDist : dist (w.A.restrictValue P (standardEnv.supportFiltration.eval2 (intPairToRat ((1 : ℤ), (0 : ℤ)))).center2)
      (supportFiberLimit (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).shiftIncrement (z' (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s))) OnePoint.infty) ≤
      3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16 := by
    have := dist_triangle (w.A.restrictValue P (standardEnv.supportFiltration.eval2 (intPairToRat ((1 : ℤ), (0 : ℤ)))).center2)
      (w.A.restrictValue P (E.eval2 (intPairToRat ((1 : ℤ), (0 : ℤ)))).center2)
      (supportFiberLimit (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).shiftIncrement (z' (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s))) OnePoint.infty)
    linarith
  have hDigitSumEq := six_div_le_level_two sc hTLeT
  have hcoe : (((3 * t)⁻¹ : ℝ≥0) : ℝ) = (3 * (t : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe]
  have e : (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) =
      2 * o + A₀ / 3 + (5 + 1 / 48) / t := by
    field_simp
    ring
  have hDivTLeSixDivT : (5 + 1 / 48 : ℝ) / t ≤ 6 / t := div_le_div_of_nonneg_right (by norm_num) hScalarCondition.le
  calc (3 * (t : ℝ))⁻¹ * dist _ _ ≤ (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) :=
        mul_le_mul_of_nonneg_left hReducedEnvDist (by positivity)
    _ = 2 * o + A₀ / 3 + (5 + 1 / 48) / t := e
    _ ≤ A₀ + 2 * o + PrimePowerApproximation.lowDigitSum sc 2 := by linarith

end ZetaTheory.Filter.ReductionEstimates
