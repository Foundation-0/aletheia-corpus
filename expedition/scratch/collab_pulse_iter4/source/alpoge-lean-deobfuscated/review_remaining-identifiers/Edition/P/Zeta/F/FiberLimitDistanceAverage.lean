/- Reading edition
Bounds the distance between the reduced fiber of a lifted family and the fiber limit at a
cusp by the average reduction distances plus first moments and small error terms.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.ZeroEstimates.R.ReducedSupportFiberComparison
public import P.Zeta.S.SaturatedFamilyApproximation
import P.Zeta.R.ReducedGenericFibreApproximation
import P.ZeroEstimates.P.ProjectiveRepresentativesAndGenericFibers
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2
import P.Auxiliary.S.SectionFiltrationFromData
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.S.SymmetricPowerGenericFiber
import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
import P.PrimeCoordinates.T.ThreePointIntegralFiberApproximation
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.Approximation15

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ReducedFibreApproximation

variable {w : ZeroEstimates.Setup2}

open Classical in
theorem fiber_limit_dist_le_average {sc : InfiniteDepthScaling} {Γ : Type} [Fintype Γ] {k : ℕ} (hk : 0 < k) (hKBound15 : (k : ℝ) ≤ sc.T)
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (hOneLeHn3 : 1 ≤ Hn) (hNuAbsLe2 : ∀ v, |(ν v : ℝ)| ≤ Hn)
    (hLogHLe : Real.log Hn ≤ sc.T) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt) (hPointAbsBound : |(pt.1 : ℝ)| ≤ Hn ∧ |(pt.2 : ℝ)| ≤ Hn)
    {t : ℝ≥0} (ht : 1 ≤ t) {R₁ D₁ o : ℝ} (hR₁ : 1 ≤ R₁) (hDOneNonneg2 : 0 ≤ D₁) (ho : 0 ≤ o) (hOBound4 : o ≤ 1) {R : ℕ}
    (hR : (t : ℝ) * (R₁ + o) + 4 ≤ R) (hR' : (R : ℝ) ≤ t * (R₁ + o) + 5)
    (hΛ : ((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 100 ≤ sc.ω.Λ) (z : Fin k → StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X)
    (hz : ∀ v, w.PathApproximation ((z v).Y X) R₁ D₁ o) :
    ∃ r : w.A.M.F, IsRat w.d r (R₁ + o + 10) (((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 10) ∧
      dist r ((averagedStructuralData hν pt t R z).Y X) ≤ o + 10 / t ∧
      sc.ω.ForMostGoodPrimes (1 / sc.T) fun P =>
        (Function.Injective fun v => ((ν v : ℤ) : algClosureZMod P)) →
        ∀ s : algClosureZMod P, (∀ v, s ≠ ((ν v : ℤ) : algClosureZMod P)) → s * (pt.2 : algClosureZMod P) = (pt.1 : algClosureZMod P) →
        ∀ (y : Fin k → (w.A.res P).M.F) (z' : OnePoint (algClosureZMod P) → (w.A.res P).M.F),
          (∀ v, z' (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) = t • y v) →
          dist (w.A.restrictValue P r) (((k : ℝ≥0) * t)⁻¹ • supportFiberLimit (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) z' (s : OnePoint (algClosureZMod P))) ≤
            (∑ v, (dist (w.A.restrictValue P ((z v).Y X)) (y v) + |(y v).mean2|)) / k + o + 10 / t := by
  classical
  generalize hMDef : (t : ℝ) * (R₁ + D₁ + 1) * sc.T = M at hΛ ⊢
  have hT := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKPos : (0 : ℝ) < k := by linarith
  have hOneLeSmallT : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hTPos2 : (0 : ℝ) < (t : ℝ) := by linarith
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hZMem : ∀ v, ZetaTheory.TransferCertificate.HasUniformPathApproximation (z v) R₁ D₁ o := fun v => approx_inputs_of_single (z v) X hX (hz v)
  obtain ⟨pointSeq, hzI, hfin, hDegBound, hdist, -⟩ := exists_saturated_approx_inputs hk hν ht (R₀ := R) hZMem hR X hX
  set matrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => chartMatrix (ν v) with hzSpec3
  have hDetOne : ∀ v, (matrices v).det = 1 := fun v => det_chart_matrix (ν v)
  have hap : Pairwise fun v v' => matrices v 0 0 * matrices v' 0 1 - matrices v 0 1 * matrices v' 0 0 ≠ 0 := pairwise_chart_det_ne_zero hν
  set ceilH : ℕ := ⌈Hn⌉₊ with hOneLeHn2
  have hHnLeCeil : Hn ≤ (ceilH : ℝ) := Nat.le_ceil Hn
  have hCeilLe : (ceilH : ℝ) ≤ Hn + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hOneLeCeil3 : 1 ≤ ceilH := by exact_mod_cast (show (1 : ℝ) ≤ ceilH by linarith)
  have hH : ∀ v, matrixHeight (matrices v) ≤ ceilH := by
    intro v
    have h1 : (ν v).natAbs ≤ ceilH := by
      have h2 : ((ν v).natAbs : ℝ) ≤ ceilH := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact (hNuAbsLe2 v).trans hHnLeCeil
      exact_mod_cast h2
    unfold matrixHeight
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> simp [hzSpec3, chartMatrix] <;> omega
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr hCoeffBound15.1
  have hoff : ∀ v, matrices v 0 0 * pt.1 + matrices v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply hCoeffBound15.2 v
    simp [hzSpec3, chartMatrix] at h
    linarith
  have hHeightLe : AuxiliaryTheory.ht pt ≤ Real.log ceilH := by
    unfold AuxiliaryTheory.ht
    have a1 : (pt.1.natAbs : ℝ) ≤ ceilH := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact hPointAbsBound.1.trans hHnLeCeil
    have a2 : (pt.2.natAbs : ℝ) ≤ ceilH := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact hPointAbsBound.2.trans hHnLeCeil
    have hmax : ((max pt.1.natAbs pt.2.natAbs : ℕ) : ℝ) ≤ ceilH := by
      push_cast; exact max_le a1 a2
    rcases Nat.eq_zero_or_pos (max pt.1.natAbs pt.2.natAbs) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast hOneLeCeil3)
    · exact Real.log_le_log (by exact_mod_cast h0) hmax
  have hOneLeProd : (1 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := one_le_mul_of_one_le_of_one_le hOneLeSmallT (by linarith)
  have hTLeM : sc.T ≤ M := hMDef ▸ le_mul_of_one_le_left hTPos.le hOneLeProd
  have hM1 : 100 ≤ M := hT.trans hTLeM
  have hTwoLeProd : (2 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hOneLeSmallT) (show (0 : ℝ) ≤ R₁ + D₁ + 1 - 2 by linarith)]
  have hTwoTLeM : 2 * sc.T ≤ M := hMDef ▸ mul_le_mul_of_nonneg_right hTwoLeProd hTPos.le
  have hMLeCube : M ≤ M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hHundredLeCube : 100 ≤ M ^ 3 := hM1.trans hMLeCube
  have hδ : 1 / M ^ 3 ≤ 1 / sc.T := one_div_le_one_div_of_le hTPos (hTLeM.trans hMLeCube)
  have hδ₁ : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; linarith
  have hLogCeilLe : Real.log ceilH ≤ 1 + sc.T := by
    have h1 : Real.log ceilH ≤ Real.log (2 * Hn) :=
      Real.log_le_log (by exact_mod_cast hOneLeCeil3) (by linarith)
    have h2 : Real.log (2 * Hn) = Real.log 2 + Real.log Hn :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hLogCeilLeCube : Real.log ceilH ≤ M ^ 3 := by linarith
  have hROffsetNonneg : (0 : ℝ) ≤ R₁ + o := by linarith
  have hRLe : (R : ℝ) ≤ 6 * ((t : ℝ) * (R₁ + D₁ + 1)) := by
    have h1 : (t : ℝ) * (R₁ + o) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
      apply mul_le_mul_of_nonneg_left _ hTPos2.le; linarith
    linarith
  have hKRLe : (k : ℝ) * R ≤ 6 * M := by
    calc (k : ℝ) * R ≤ sc.T * (6 * ((t : ℝ) * (R₁ + D₁ + 1))) :=
          mul_le_mul hKBound15 hRLe (Nat.cast_nonneg _) hTPos.le
      _ = 6 * M := by rw [← hMDef]; ring
  have hM2 : (6 : ℝ) ≤ M ^ 2 := by nlinarith [hM1]
  have hρ : (k : ℝ) * R ≤ M ^ 3 :=
    hKRLe.trans (by calc 6 * M ≤ M ^ 2 * M := mul_le_mul_of_nonneg_right hM2 (by linarith)
      _ = M ^ 3 :=     by ring)
  have hDegSumLe : ∑ v, w.d.D (pointSeq v) ≤ M := by
    calc ∑ v, w.d.D (pointSeq v) ≤ ∑ _v : Fin k, (t : ℝ) * D₁ := Finset.sum_le_sum fun v _ => hDegBound v
      _ = k * ((t : ℝ) * D₁) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ sc.T * ((t : ℝ) * (R₁ + D₁ + 1)) := by
          apply mul_le_mul hKBound15 _ (by positivity) hTPos.le
          apply mul_le_mul_of_nonneg_left _ hTPos2.le; linarith
      _ = M := by rw [← hMDef]; ring
  have hB : ∑ v, w.d.D (pointSeq v) ≤ M ^ 3 := hDegSumLe.trans hMLeCube
  have hCubePowLe : (M ^ 3) ^ 20 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hΛ
  obtain ⟨hFiniteBasic, hFBound, hFirstMomentBound, hRefinement, hMain2⟩ :=
    dist_reduced_genericFiber_limit_le w.additionLawsExistIff sc.ω hHundredLeCube hδ hδ₁ matrices hDetOne hap hH hp hoff hOneLeCeil3 hLogCeilLeCube hzI hfin hρ hB hCubePowLe
  set fZero := (gradedDataOfIntegralMatrices matrices hDetOne hap pointSeq R hzI).eval2 (intPairToRat pt) with hF0
  set c : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hc
  have hCEq : (c : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hc]; push_cast; ring
  have hKTPos : (0 : ℝ) < (k : ℝ) * t := by positivity
  have hc1 : ((k : ℝ) * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hOneLeK hOneLeSmallT)
  have hMomentBound : ∀ v, |(pointSeq v).mean2| ≤ (t : ℝ) * o + 4 := by
    intro v
    have h1 := Filtration2.abs_degree_sub_le_dist hm (pointSeq v) (t • (z v).Y X)
    rw [Filtration2.degree_smul, (z v).mean X hX, mul_zero, sub_zero] at h1
    exact h1.trans (hdist v)
  have hRatSmul := IsRat.smul w.additionLawsExistIff (IsRat.center2 w.additionLawsExistIff hFiniteBasic hFBound) c
  refine ⟨c • fZero.center2, hRatSmul.mono ?_ ?_, ?_, ?_⟩
  ·
    have hSumMomentLe : |fZero.mean2| ≤ k * ((t : ℝ) * o + 4) := by
      rw [hFirstMomentBound]
      calc |∑ v, (pointSeq v).mean2| ≤ ∑ v, |(pointSeq v).mean2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 4) := Finset.sum_le_sum fun v _ => hMomentBound v
        _ = k * ((t : ℝ) * o + 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hCEq]
    have hto : (t : ℝ) * o ≤ t := by simpa using mul_le_mul_of_nonneg_left hOBound4 hTPos2.le
    calc ((k : ℝ) * t)⁻¹ * (k * R + |fZero.mean2|) ≤ ((k : ℝ) * t)⁻¹ * (k * R + k * ((t : ℝ) * o + 4)) := by
          gcongr
      _ = (R + t * o + 4) / t := by field_simp; ring
      _ ≤ R₁ + o + 10 := by
          rw [div_le_iff₀ hTPos2]
          linarith
  ·
    have hOneLeR : (1 : ℝ) ≤ R := by
      have := mul_nonneg hTPos2.le hROffsetNonneg; linarith
    have hTRLeM : (t : ℝ) * (R₁ + D₁ + 1) ≤ M :=
      hMDef ▸ le_mul_of_one_le_right (by linarith) (by linarith)
    have hCeilPos : (0 : ℝ) < ceilH := by exact_mod_cast hOneLeCeil3
    have hOneLeCeilReal : (1 : ℝ) ≤ ceilH := by exact_mod_cast hOneLeCeil3
    have hLogLe : Real.log (2 * ceilH * k * R) ≤ 9 * M := by
      rw [Real.log_mul (mul_pos (mul_pos two_pos hCeilPos) hKPos).ne' (ne_of_gt (by linarith)),
        Real.log_mul (mul_pos two_pos hCeilPos).ne' hKPos.ne', Real.log_mul (by norm_num) hCeilPos.ne']
      have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h2 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos hKPos
      have h3 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hHtNonneg : 0 ≤ AuxiliaryTheory.ht pt := Real.log_natCast_nonneg _
    have hLogNonneg : 0 ≤ Real.log (2 * ceilH * k * R) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hOneLeCeilReal) hOneLeK) hOneLeR)
    have hsq : ((k : ℝ) * R) ^ 2 ≤ 36 * M ^ 2 := by
      calc ((k : ℝ) * R) ^ 2 ≤ (6 * M) ^ 2 := pow_le_pow_left₀ (by positivity) hKRLe 2
        _ = 36 * M ^ 2 := by ring
    have hHtLe2 : AuxiliaryTheory.ht pt ≤ M := by linarith
    have e1 : ((k : ℝ) * R) ^ 2 * AuxiliaryTheory.ht pt ≤ 36 * M ^ 3 := by
      calc ((k : ℝ) * R) ^ 2 * AuxiliaryTheory.ht pt ≤ 36 * M ^ 2 * M := mul_le_mul hsq hHtLe2 hHtNonneg (by positivity)
        _ = 36 * M ^ 3 := by ring
    have e2 : 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * ceilH * k * R) ≤ 648000 * M ^ 3 := by
      calc 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * ceilH * k * R)
          = 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ceilH * k * R)) := by ring
        _ ≤ 2000 * (36 * M ^ 2 * (9 * M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq hLogLe hLogNonneg (by positivity)) (by norm_num)
        _ = 648000 * M ^ 3 := by ring
    have hbound : w.d.D fZero ≤ 648037 * M ^ 3 := by linarith
    have hMillionLe : (10 : ℝ) ^ 6 ≤ M ^ 7 := by
      calc (10 : ℝ) ^ 6 ≤ 100 ^ 7 := by norm_num
        _ ≤ M ^ 7 := pow_le_pow_left₀ (by norm_num) hM1 7
    have hB0 : 0 ≤ 648037 * M ^ 3 := by positivity
    rw [hCEq]
    calc ((k : ℝ) * t)⁻¹ * w.d.D fZero ≤ ((k : ℝ) * t)⁻¹ * (648037 * M ^ 3) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ 1 * (648037 * M ^ 3) := mul_le_mul_of_nonneg_right hc1 hB0
      _ ≤ 10 ^ 6 * M ^ 3 := by linarith
      _ ≤ M ^ 7 * M ^ 3 := mul_le_mul_of_nonneg_right hMillionLe (by positivity)
      _ = M ^ 10 := by ring
  ·
    have hF0Prop : (gradedDataOfIntegralMatrices matrices hDetOne hap pointSeq R hzI).IsAdapted (intPairToRat pt) := isAdapted_of_coprime_off_rows hDetOne hap hp hoff pointSeq R hzI
    have hEvalEq12 : (gradedDataOfIntegralMatrices matrices hDetOne hap pointSeq R hzI).supportFiltration.eval2 (intPairToRat pt) = fZero := LocalModels.Data2.supportFiltration_eval_of_adapted _ hF0Prop
    have hd := LocalModels.dist_supportFiltration_eval_le (gradedDataOfIntegralMatrices matrices hDetOne hap pointSeq R hzI) (truncatedChartData hν t R z X) rfl (intPairToRat pt) hF0Prop.1
    rw [hEvalEq12] at hd
    have hDistLe : ∀ v, dist (pointSeq v) (LocalModels.normalizeTrunc R (t • (z v).Y X)) ≤ (t : ℝ) * o + 5 := by
      intro v
      rw [dist_comm]
      have hWitness : dist (t • (z v).Y X) (pointSeq v) ≤ (t : ℝ) * o + 4 := by rw [dist_comm]; exact hdist v
      have := dist_normalizeTrunc_bounded_le (w := w) (x := t • (z v).Y X) (bounded_of_integerStep2 (hzI v)) hWitness
      linarith
    have hsum : ∑ v, dist ((gradedDataOfIntegralMatrices matrices hDetOne hap pointSeq R hzI).z v) ((truncatedChartData hν t R z X).z v) ≤
        k * ((t : ℝ) * o + 5) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 5) := Finset.sum_le_sum fun v _ => hDistLe v
        _ = k * ((t : ℝ) * o + 5) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := Filtration2.dist_truncation_le hm fZero ((truncatedChartData hν t R z X).supportFiltration.eval2 (intPairToRat pt))
    show dist (c • fZero.center2) (c • ((truncatedChartData hν t R z X).supportFiltration.eval2 (intPairToRat pt)).center2) ≤ o + 10 / t
    rw [MetricCone.dist_smul_smul, hCEq]
    calc ((k : ℝ) * t)⁻¹ * dist fZero.center2 ((truncatedChartData hν t R z X).supportFiltration.eval2 (intPairToRat pt)).center2
        ≤ ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 5)) :=
          mul_le_mul_of_nonneg_left (h1.trans (hd.trans hsum)) (by positivity)
      _ = o + 5 / t := by field_simp
      _ ≤ o + 10 / t := by
          have : (5 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) hTPos2.le
          linarith
  ·
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hMain2 le_rfl ?_
    intro P _ hP hPAux s hSMem hVal3 y z' hz'
    have hInjective : Function.Injective fun v => (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) :=
      fun a b h => hPAux (OnePoint.coe_injective h)
    have hLiftZero : ∀ v, evalFirstRow (matrices v) (LocalModels.point2 (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) = 0 := by
      intro v
      show evalFirstRow (matrices v) (((ν v : ℤ) : algClosureZMod P), 1) = 0
      simp [evalFirstRow, hzSpec3, chartMatrix]
    have hsr : (s : OnePoint (algClosureZMod P)) ∉ Set.range fun v => (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
      rintro ⟨v, hWitness⟩
      exact hSMem v (OnePoint.coe_injective hWitness).symm
    have hCoordEq : (LocalModels.point2 (s : OnePoint (algClosureZMod P))).1 * (pt.2 : algClosureZMod P) =
        (LocalModels.point2 (s : OnePoint (algClosureZMod P))).2 * (pt.1 : algClosureZMod P) := by
      show s * (pt.2 : algClosureZMod P) = 1 * (pt.1 : algClosureZMod P)
      rw [one_mul]; exact hVal3
    have h := hP _ hInjective hLiftZero _ hsr hCoordEq z'
    simp only [hz'] at h
    have e1 : ∀ v, dist (w.A.restrictValue P (pointSeq v)) (t • y v) ≤
        ((t : ℝ) * o + 4) + t * dist (w.A.restrictValue P ((z v).Y X)) (y v) := by
      intro v
      calc dist (w.A.restrictValue P (pointSeq v)) (t • y v)
          ≤ dist (w.A.restrictValue P (pointSeq v)) (w.A.restrictValue P (t • (z v).Y X)) +
            dist (w.A.restrictValue P (t • (z v).Y X)) (t • y v) := dist_triangle _ _ _
        _ ≤ ((t : ℝ) * o + 4) + t * dist (w.A.restrictValue P ((z v).Y X)) (y v) := by
            gcongr
            · exact (lipschitz_reduce P _ _).trans (hdist v)
            · rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul]
    have e2 : |∑ v, (t • y v).mean2| ≤ t * ∑ v, |(y v).mean2| := by
      simp only [Filtration2.degree_smul]
      rw [← Finset.mul_sum, abs_mul, NNReal.abs_eq]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) t.2
    have hDistSumLe : ∑ v, dist (w.A.restrictValue P (pointSeq v)) (t • y v) ≤
        k * ((t : ℝ) * o + 4) + t * ∑ v, dist (w.A.restrictValue P ((z v).Y X)) (y v) := by
      calc _ ≤ ∑ v, (((t : ℝ) * o + 4) + t * dist (w.A.restrictValue P ((z v).Y X)) (y v)) :=
            Finset.sum_le_sum fun v _ => e1 v
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    set distSum := ∑ v, dist (w.A.restrictValue P ((z v).Y X)) (y v)
    set momentSum := ∑ v, |(y v).mean2|
    have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
    have hBoundLe : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * distSum + 1 / sc.T + t * momentSum) ≤
        (distSum + momentSum) / k + o + 10 / t := by
      have hBoundEq : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * distSum + 1 / sc.T + t * momentSum) =
          o + 4 / t + (distSum + momentSum) / k + 1 / (k * t * sc.T) := by field_simp; ring
      have hTLeProd : (t : ℝ) ≤ k * t * sc.T := by
        calc (t : ℝ) = t * 1 := by ring
          _ ≤ t * (k * sc.T) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hOneLeK hOneLeT) hTPos2.le
          _ = k * t * sc.T := by ring
      have hInvLe : 1 / ((k : ℝ) * t * sc.T) ≤ 1 / t := one_div_le_one_div_of_le hTPos2 hTLeProd
      have hFracLe : 4 / (t : ℝ) + 1 / t ≤ 10 / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hTPos2.le
      rw [hBoundEq]; linarith
    rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hCEq]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hBoundLe
    linarith [h, e2, hDistSumLe]

end ZetaTheory.WeightedStepFiberCompatibility.Approximation15
