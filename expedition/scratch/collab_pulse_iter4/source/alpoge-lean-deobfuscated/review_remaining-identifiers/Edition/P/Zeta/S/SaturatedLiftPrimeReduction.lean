/- Reading edition
Defines the projective reduction of an integer point modulo P. It checks that reduced
chart points stay distinct and avoid the target, then bounds the prime-level distance of
the saturated lift by averaged component distances.
-/

module

public import P.Zeta.W.WeightedPushedFamilyValuation
import P.Zeta.G.GenericFiberReductionBounds
import P.Zeta.S.ScaledTruncationApproximation
import P.ZeroEstimates.R.ReducedSupportFiberComparison
import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.ZeroEstimates.P.ProjectiveRepresentativesAndGenericFibers
import P.ZeroEstimates.P.ProjectiveRowZerosAndPrimeExclusions
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.PrimeCoordinates.C.ChartSupportFrobeniusData
import P.Auxiliary.S.SymmetricPowerGenericFiber
import P.PrimeCoordinates.T.ThreePointIntegralFiberApproximation
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.F.FiltrationSupportAndDensity
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.Approximation15

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.FiberTransferBounds

variable {w : ZeroEstimates.Setup2}

def reducePointMod (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

private theorem shift_fibreInterp_eq_fiberLimit (w : ZeroEstimates.Setup2) (P : Nat.Primes) (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    (w.core P).shiftIncrement (fibreInterp (P : ℕ) C Z r) = supportFiberLimit (P : ℕ) (C.map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)))
      (fun s => (w.core P).shiftIncrement (Z (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s))) (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) r) := by
  unfold fibreInterp Core.shiftIncrement
  rw [supportFiberLimit_map]

private theorem int_cast_eq_iff_dvd_sub (P : Nat.Primes) (x y : ℤ) : (x : algClosureZMod P) = (y : algClosureZMod P) ↔ ((P : ℕ) : ℤ) ∣ x - y := by
  rw [← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff (algClosureZMod P) (P : ℕ)]

private theorem reduced_points_distinct_valid (P : Nat.Primes) {k : ℕ} {ν : Fin k → ℤ} {pt : ℤ × ℤ}
    (hd : ∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') (ho : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2) :
    (Function.Injective fun v => ((ν v : algClosureZMod P) : OnePoint (algClosureZMod P))) ∧
      (∀ v, evalFirstRow (chartMatrix (ν v)) (LocalModels.point2 ((ν v : algClosureZMod P) : OnePoint (algClosureZMod P))) = 0) ∧
      AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (reducePointMod (P : ℕ) pt) ∉ Set.range (fun v => ((ν v : algClosureZMod P) : OnePoint (algClosureZMod P))) ∧
      (LocalModels.point2 (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (reducePointMod (P : ℕ) pt))).1 * (pt.2 : algClosureZMod P) =
        (LocalModels.point2 (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (reducePointMod (P : ℕ) pt))).2 * (pt.1 : algClosureZMod P) ∧
      (∀ v, AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν v))) = ((ν v : algClosureZMod P) : OnePoint (algClosureZMod P))) ∧
      Function.Injective fun v => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν v)) := by
  have hEmbeddingSomeInt : ∀ a : ℤ, AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some a)) = ((a : algClosureZMod P) : OnePoint (algClosureZMod P)) :=
    fun a => by simp [AuxiliaryTheory.PrimeCoordinates.embed2, IntegralProjectivePoint.weightLevelSet]
  have hinj : Function.Injective fun v => ((ν v : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
    intro v v' h
    by_contra hNonzero
    exact hd v v' hNonzero ((int_cast_eq_iff_dvd_sub P _ _).1 (OnePoint.coe_injective h))
  refine ⟨hinj, fun v => ?_, ?_, ?_, fun v => hEmbeddingSomeInt (ν v), ?_⟩
  · simp [evalFirstRow, chartMatrix, LocalModels.point2]
  · rintro ⟨v, hVSpec⟩
    unfold reducePointMod at hVSpec
    split_ifs at hVSpec with h0
    · simp [AuxiliaryTheory.PrimeCoordinates.embed2] at hVSpec
    · have h2 : (pt.2 : algClosureZMod P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective
        simpa using h
      simp [AuxiliaryTheory.PrimeCoordinates.embed2] at hVSpec
      apply ho v
      rw [← int_cast_eq_iff_dvd_sub]
      push_cast
      rw [hVSpec]
      field_simp
  · unfold reducePointMod
    split_ifs with h0
    · have h2 : (pt.2 : algClosureZMod P) = 0 := by
        have := congrArg (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)) h0
        simpa using this
      simp [AuxiliaryTheory.PrimeCoordinates.embed2, LocalModels.point2, h2]
    · have h2 : (pt.2 : algClosureZMod P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective
        simpa using h
      simp [AuxiliaryTheory.PrimeCoordinates.embed2, LocalModels.point2]
      field_simp
  · intro v v' h
    apply hinj
    have := congrArg (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P)) h
    simp only [hEmbeddingSomeInt] at this
    exact this

open Classical in
theorem saturated_lift_prime_dist_le {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (hKLe13 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (hCoeffBound15 : admissiblePoint ν pt) (hCoordBounds3 : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (hTLeG2 : (t : ℝ) ≤ sc.G) (R : ℕ) (hRLe11 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (z : Fin k → StructuralData w Γ) {o : ℝ} (ho : ∀ v, HasUniformBoundedApproximation (z v) (R / t) o)
    (hz : ∀ v, TransferCertificate.HasUniformPathApproximation (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    sc.ω.ForMostGoodPrimes (1 / sc.T) fun P =>
      (Function.Injective fun v => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν v))) ∧
      ∀ (y : Fin k → (w.core P).W'.M.F) (Z : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F),
        (∀ v, Z (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν v))) = t • y v) →
        dist (w.A.restrictValue P ((averagedStructuralData hν pt t R z).Y X))
          ((w.core P).shiftIncrement (((k : ℝ≥0) * t)⁻¹ •
            fibreInterp (P : ℕ) (Finset.univ.image fun v => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν v))) Z (reducePointMod (P : ℕ) pt))) ≤
          2 * (∑ v, dist (w.A.restrictValue P ((z v).Y X)) ((w.core P).shiftIncrement (y v))) / k + 10 * o + 20 / t + 10 / sc.T := by
  classical
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have htPosReal : (0 : ℝ) < t := lt_of_lt_of_le hTPos htT
  have htPos2 : 0 < t := by exact_mod_cast htPosReal
  have hThreeLeKReal : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkPosReal : (0 : ℝ) < k := by linarith
  set H : ℝ := sc.T ^ (1 / 1000 : ℝ) with hHEq2
  have hOneLeH : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hHT : H ≤ sc.T := by
    calc H ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hOffsetNonneg : 0 ≤ o := by
    obtain ⟨u, -, hud⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hud
  have hExistsCoordinate : ∀ v, ∃ roundedPoint : w.A.M.F, w.A.isFiniteBasic roundedPoint ∧ LocalModels.IsIntegerStep roundedPoint (2 * R + 2) ∧ w.d.D roundedPoint ≤ t * sc.G ^ 20 ∧
      dist roundedPoint (t • (z v).Y X) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) := by
    intro v
    obtain ⟨u, hUMem5, hud⟩ := ho v X hX
    exact exists_finiteBasic_integerStep_approx w ((z v).mean X hX) htPos2 hUMem5 hud (hz v X hX)
  choose roundedPoint hZFinite hIntegral11 hDegreeBound15 hDist11 using hExistsCoordinate
  have hℓ : ∀ v, dist (LocalModels.normalizeTrunc R (t • (z v).Y X)) (t • (z v).Y X) ≤ 2 * (t * o) + 1 := by
    intro v
    obtain ⟨u, hUMem5, hud⟩ := ho v X hX
    exact dist_normalize_trunc_smul_le3 htPos2 hUMem5 hud
  set matrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => chartMatrix (ν v) with hzSpec3
  have hDetOne : ∀ v, (matrices v).det = 1 := fun v => det_chart_matrix (ν v)
  have hap : Pairwise fun v v' => matrices v 0 0 * matrices v' 0 1 - matrices v 0 1 * matrices v' 0 0 ≠ 0 := pairwise_chart_det_ne_zero hν
  set D₂ := gradedDataOfIntegralMatrices matrices hDetOne hap roundedPoint (2 * R + 2) hIntegral11 with hNondeg3
  set F₂ := D₂.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) with hF₂
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 hCoeffBound15.1
  have hPointCastNeZero : ((pt.1 : ℚ), (pt.2 : ℚ)) ≠ 0 := castPair_ne_zero 0 zero_ne_one hp
  set cc : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hcc
  have hCcCastEq : (cc : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hcc]; push_cast; ring
  have hY : (averagedStructuralData hν pt t R z).Y X = cc • ((truncatedChartData hν t R z X).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2 := rfl
  have hGradedComparison := LocalModels.dist_supportFiltration_eval_le (truncatedChartData hν t R z X) D₂ rfl _ hPointCastNeZero
  have hZNormalizeTrunc : ∀ v, (truncatedChartData hν t R z X).z v = LocalModels.normalizeTrunc R (t • (z v).Y X) := fun v => rfl
  have hZEqCoordinate : ∀ v, D₂.z v = roundedPoint v := fun v => rfl
  simp only [hZNormalizeTrunc, hZEqCoordinate] at hGradedComparison
  have hTruncDistBound : ∀ v, dist (LocalModels.normalizeTrunc R (t • (z v).Y X)) (roundedPoint v) ≤ 3 + 2 * (t * (1 / sc.T)) + 6 * (t * o) := by
    intro v
    have := dist_triangle (LocalModels.normalizeTrunc R (t • (z v).Y X)) (t • (z v).Y X) (roundedPoint v)
    linarith [hℓ v, hDist11 v, dist_comm (roundedPoint v) (t • (z v).Y X)]
  have hCenteredDistBound : dist ((averagedStructuralData hν pt t R z).Y X) (cc • F₂.center2) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := by
    rw [hY, AuxiliaryTheory.MetricCone.dist_smul_smul]
    gcongr
    calc _ ≤ _ := Filtration2.dist_truncation_le (mass_sub_eq_one w.A) _ _
      _ ≤ _ := hGradedComparison
      _ ≤ ∑ _v : Fin k, (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o)) := Finset.sum_le_sum fun v _ => hTruncDistBound v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  set Hn : ℕ := ⌈H⌉₊ with hOneLeHn3
  have hOneLeHn : 1 ≤ Hn := Nat.one_le_iff_ne_zero.2 (by
    rw [hOneLeHn3]; exact (Nat.ceil_pos.2 (by linarith)).ne')
  have hHnLeHAddOne : (Hn : ℝ) ≤ H + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hsup : ∀ v, matrixHeight (matrices v) ≤ Hn := by
    intro v
    have hν' : (ν v).natAbs ≤ Hn := by
      have h1 : ((ν v).natAbs : ℝ) ≤ H := by rw [Nat.cast_natAbs, Int.cast_abs]; exact hCoordBounds3.1 v
      exact_mod_cast h1.trans (Nat.le_ceil H)
    unfold matrixHeight
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j <;> simp [matrices, chartMatrix, hOneLeHn, hν']
  have hoff : ∀ v, matrices v 0 0 * pt.1 + matrices v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply hCoeffBound15.2 v
    simp [matrices, chartMatrix] at h
    linarith
  have hB : ∑ v, w.d.D (roundedPoint v) ≤ k * (t * sc.G ^ 20) := by
    calc _ ≤ ∑ _v : Fin k, t * sc.G ^ 20 := Finset.sum_le_sum fun v _ => hDegreeBound15 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKLeG : (k : ℝ) ≤ sc.G := hKLe13.trans (hHT.trans hTLeG)
  have hQ : (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 5 := by
    have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hOneLeG
    have hRadiusLeFourGFourth : ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 4 := by push_cast; linarith
    calc (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ sc.G * (4 * sc.G ^ 4) := by gcongr
      _ = 4 * sc.G ^ 5 := by ring
  have hKTGPowBound : (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G ^ 22 := by
    calc (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G * (sc.G * sc.G ^ 20) := by gcongr
      _ = sc.G ^ 22 := by ring
  have hL : Real.log (2 * Hn * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ))) ≤ 16 * sc.G ^ 6 := by
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : (Hn : ℝ) ≤ 2 * sc.G := by linarith
    calc 2 * (Hn : ℝ) * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ)) ≤ 2 * (2 * sc.G) * (4 * sc.G ^ 5) := by gcongr
      _ = 16 * sc.G ^ 6 := by ring
  have hParameterBound := shifted_error_sum_le_inv hHundredLeT hTLeG hΛ (by positivity) hQ hKTGPowBound hL
  have hM1 := reduceFiltration_genericFiber_dist_le w.additionLawsExistIff sc.ω (by positivity : (0 : ℝ) < 1 / (2 * sc.T)) matrices hDetOne hap hOneLeHn hsup hp hoff roundedPoint
    hIntegral11 hZFinite hB hParameterBound
  have hM2 := forMostGoodPrimes_not_dvd_diff_and_pt sc.ω hν hCoeffBound15 hOneLeH hKLe13 hCoordBounds3.1 hCoordBounds3.2.1 hCoordBounds3.2.2
  have hn := four_mul_cube_div_le_inv_two_T hHundredLeT hTLeG hΛ (by linarith) hHT
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hM2 hM1) (by
    have : 1 / (2 * sc.T) + 1 / (2 * sc.T) = 1 / sc.T := by field_simp; ring
    linarith) ?_
  intro P _ hPQ
  obtain ⟨⟨hd, hPCondition⟩, hfP⟩ := hPQ
  obtain ⟨hCastInj, hNodeCondition, hSMem, hSSpec, hMapSpec, hMapInj⟩ := reduced_points_distinct_valid P hd hPCondition
  refine ⟨hMapInj, fun y Z hZSpec => ?_⟩
  set nd : Fin k → OnePoint (algClosureZMod P) := fun v => ((ν v : algClosureZMod P) : OnePoint (algClosureZMod P)) with hnd
  set s : OnePoint (algClosureZMod P) := AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (reducePointMod (P : ℕ) pt) with hs
  set extend : OnePoint (algClosureZMod P) → (w.A.res P).M.F :=
    fun u => (w.core P).shiftIncrement (Z (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) u)) with hZAuxEq
  have hExtendEq : ∀ v, extend (nd v) = t • (w.core P).shiftIncrement (y v) := by
    intro v
    simp only [hZAuxEq, hnd]
    rw [← hMapSpec v, Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective, hZSpec v, Core.pushforward_smul]
  have hC : (Finset.univ.image fun v => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν v))).map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) =
      Finset.univ.image nd := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  have htarget : (w.core P).shiftIncrement (cc • fibreInterp (P : ℕ) (Finset.univ.image fun v => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν v))) Z
      (reducePointMod (P : ℕ) pt)) = cc • supportFiberLimit (P : ℕ) (Finset.univ.image nd) extend s := by
    rw [Core.pushforward_smul, shift_fibreInterp_eq_fiberLimit, hC]
  rw [htarget]
  have hSubUnitEqOne : mass2 ((w.A.res P).M.Sub Unit) = 1 := ForwardStep.mass_eq_one (w.A.res P)
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  set H₀ := supportFiberLimit (P : ℕ) (Finset.univ.image nd) extend s with hHeightLe24
  set coordWeight : Fin k → ℝ := fun v => dist (w.A.restrictValue P ((z v).Y X)) ((w.core P).shiftIncrement (y v)) with hWeightEq
  have hFieldEstimate := hfP nd hCastInj hNodeCondition s hSMem hSSpec extend
  have hMomentLe : ∀ v, |((w.core P).shiftIncrement (y v)).mean2| ≤ coordWeight v := by
    intro v
    have h := Filtration2.abs_degree_sub_le_dist hSubUnitEqOne (w.A.restrictValue P ((z v).Y X)) ((w.core P).shiftIncrement (y v))
    rw [(degree_reduce P _).1, (z v).mean X hX, zero_sub, abs_neg] at h
    exact h
  have hFirstMomentBound : |H₀.mean2| ≤ t * ∑ v, coordWeight v := by
    rw [hHeightLe24, firstMoment_supportFiberLimit (p := (P : ℕ)) (N := Finset.univ.image nd) (z := extend) (s := s),
      Finset.sum_image (fun a _ b _ h => hCastInj h)]
    simp only [hExtendEq, Filtration2.degree_smul]
    rw [← Finset.mul_sum, abs_mul, abs_of_nonneg htPosReal.le]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => hMomentLe v)
  have hCenteredDistLe : dist (w.A.restrictValue P F₂).center2 H₀ ≤ dist (w.A.restrictValue P F₂) H₀ + |H₀.mean2| := by
    set G₀ := w.A.restrictValue P F₂
    have h1 := Filtration2.dist_sq_eq_truncation_add_degree hSubUnitEqOne G₀.center2 H₀
    rw [Filtration2.truncation_idempotent hSubUnitEqOne, Filtration2.degree_truncation hSubUnitEqOne] at h1
    have h2 := Filtration2.dist_truncation_le hSubUnitEqOne G₀ H₀
    have h3 := dist_nonneg (x := G₀.center2) (y := H₀.center2)
    have h4 := dist_nonneg (x := G₀.center2) (y := H₀)
    have h5 := dist_nonneg (x := G₀) (y := H₀)
    have hAbsFirstMomentNonneg := abs_nonneg H₀.mean2
    have h7 := sq_abs H₀.mean2
    have hb2 : dist G₀.center2 H₀.center2 ^ 2 ≤ dist G₀ H₀ ^ 2 := by nlinarith only [h2, h3]
    have hCenteredDistSqLe : dist G₀.center2 H₀ ^ 2 ≤ (dist G₀ H₀ + |H₀.mean2|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, hAbsFirstMomentNonneg]
    nlinarith only [hCenteredDistSqLe, h4, h5, hAbsFirstMomentNonneg]
  have hCoordDistBound : ∀ v, dist (w.A.restrictValue P (roundedPoint v)) (extend (nd v)) ≤ (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * coordWeight v := by
    intro v
    rw [hExtendEq v]
    have h1 : dist (w.A.restrictValue P (roundedPoint v)) (w.A.restrictValue P (t • (z v).Y X)) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) :=
      (lipschitz_reduce P _ _).trans (hDist11 v)
    have h2 : dist (w.A.restrictValue P (t • (z v).Y X)) (t • (w.core P).shiftIncrement (y v)) = t * coordWeight v := by
      rw [ArithmeticModel.reduce_smul, AuxiliaryTheory.MetricCone.dist_smul_smul]
    linarith [dist_triangle (w.A.restrictValue P (roundedPoint v)) (w.A.restrictValue P (t • (z v).Y X)) (t • (w.core P).shiftIncrement (y v))]
  have hsum : ∑ v, dist (w.A.restrictValue P (roundedPoint v)) (extend (nd v)) ≤
      k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, coordWeight v := by
    calc _ ≤ ∑ v, ((2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * coordWeight v) := Finset.sum_le_sum fun v _ => hCoordDistBound v
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
  have hDistReduceCentered : dist (w.A.restrictValue P (cc • F₂.center2)) (cc • H₀) ≤
      (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, coordWeight v) +
        t * ∑ v, coordWeight v) := by
    rw [ArithmeticModel.reduce_smul, Lift.reduce_centered, AuxiliaryTheory.MetricCone.dist_smul_smul]
    gcongr
    linarith
  have hDistReduceSat : dist (w.A.restrictValue P ((averagedStructuralData hν pt t R z).Y X)) (w.A.restrictValue P (cc • F₂.center2)) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := (lipschitz_reduce P _ _).trans hCenteredDistBound
  have hReducedDistTriangle := dist_triangle (w.A.restrictValue P ((averagedStructuralData hν pt t R z).Y X)) (w.A.restrictValue P (cc • F₂.center2)) (cc • H₀)
  set sumDist := ∑ v, coordWeight v with hSd
  have hKTPos : (0 : ℝ) < k * t := by positivity
  have e1 : (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) = 3 / t + 2 / sc.T + 6 * o := by
    rw [hCcCastEq]; field_simp
  have e2 : (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * sumDist) + t * sumDist) =
      1 / (4 * sc.T * (k * t)) + (2 / t + 2 / sc.T + 4 * o) + 2 * sumDist / k := by
    rw [hCcCastEq]; field_simp; ring
  have hInvProductLeInvT : 1 / (4 * sc.T * (k * t)) ≤ 1 / t := by
    apply one_div_le_one_div_of_le htPosReal
    have h1 : (1 : ℝ) ≤ 4 * sc.T * k := by nlinarith only [hHundredLeT, hThreeLeKReal]
    calc (t : ℝ) = 1 * t := (one_mul _).symm
      _ ≤ (4 * sc.T * k) * t := by gcongr
      _ = 4 * sc.T * (k * t) := by ring
  have hTwiceAvgDistEq : 2 * sumDist / k = 2 * (∑ v, dist (w.A.restrictValue P ((z v).Y X)) ((w.core P).shiftIncrement (y v))) / k := rfl
  have htInvNonneg : 0 ≤ 1 / (t : ℝ) := by positivity
  have hTInvNonneg : 0 ≤ 1 / sc.T := by positivity
  have f1 : 20 / (t : ℝ) = 20 * (1 / t) := by ring
  have f2 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  have hThreeDivtEq : 3 / (t : ℝ) = 3 * (1 / t) := by ring
  have hTwoDivtEq : 2 / (t : ℝ) = 2 * (1 / t) := by ring
  have hTwoDivTEq : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [hReducedDistTriangle, hDistReduceSat, hDistReduceCentered, e1, e2, hInvProductLeInvT, hTwiceAvgDistEq, htInvNonneg, hTInvNonneg, f1, f2, hThreeDivtEq, hTwoDivtEq, hTwoDivTEq]

end ZetaTheory.GradedFlag.Approximation15
