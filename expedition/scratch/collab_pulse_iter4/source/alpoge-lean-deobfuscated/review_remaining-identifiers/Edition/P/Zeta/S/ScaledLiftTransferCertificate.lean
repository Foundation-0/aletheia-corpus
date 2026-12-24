/- Reading edition
Combines filtration step bounds, chart matrix height estimates and grid approximations to
show that the threefold scaled saturated lift of a family satisfies transfer certificate
bounds with constants G^4 and G^30.
-/

module

public import P.Zeta.W.WeightedPushedFamilyValuation
import P.Zeta.C.ChartFiberAverageEstimates
import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.ZeroEstimates.I.IntegerStepRationalApproximation
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.S.SumCertificatesForFiltrationSums
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.F.FiltrationOrderLimitsAndTruncationBounds
import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Full2.LiftTransferCertificate

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

private theorem supported_in_of_is_bounded_by {L : Type} [CompleteValuedLattice L] {x : Filtration2 L} {R : ℝ} (h : IsBoundedBy x R) : x.SupportedIn R :=
  ⟨fun _ ha => top_unique (h.1 ▸ x.anti ha), h.2⟩

private theorem is_bounded_by_of_supported_in {L : Type} [CompleteValuedLattice L] {x : Filtration2 L} {R : ℝ} (h : x.SupportedIn R) : IsBoundedBy x R :=
  ⟨h.low _ le_rfl, h.high⟩

private theorem is_integer_step_mono3 {z : w.A.M.F} {R R' : ℕ} (h : LocalModels.IsIntegerStep z R) (hR : R ≤ R') :
    LocalModels.IsIntegerStep z R' := by
  have hR' : (R : ℝ) ≤ R' := by exact_mod_cast hR
  refine ⟨h.1, top_unique (h.2.1 ▸ z.anti (by linarith)), bot_unique (h.2.2 ▸ z.anti (by linarith))⟩

private theorem supported_in_smul_of_is_bounded_by_div {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : IsBoundedBy u (R / t)) : (t • u).SupportedIn (R : ℝ≥0) := by
  have hScalarCondition : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  have hc : (t • u).truncate2 (R : ℝ≥0) = t • u := by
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
  have := Filtration2.truncate_supportedIn (t • u) (R : ℝ≥0)
  rwa [hc] at this


private theorem matrix_height_chart_matrix_le (a : ℤ) : matrixHeight (chartMatrix a) ≤ 1 + a.natAbs := by
  unfold matrixHeight
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [chartMatrix]

private theorem chart_generic_fiber_finite_and_degree_le {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    (y : Fin k → w.A.M.F) (N : ℕ) (hy : ∀ v, LocalModels.IsIntegerStep (y v) N) (hf : ∀ v, w.A.isFiniteBasic (y v)) :
    w.A.isFiniteBasic ((chartData hν y N hy).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) ∧
    w.d.D ((chartData hν y N hy).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
      ((k : ℝ) * N) ^ 2 * ht pt + 2000 * ((k : ℝ) * N) ^ 2 *
        Real.log (2 * (Finset.univ.sup fun v => matrixHeight (chartMatrix (ν v)) : ℕ) * ((k : ℝ) * N)) := by
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 hCoeffBound15.1
  have hDenomNe : ∀ v, chartMatrix (ν v) 0 0 * pt.1 + chartMatrix (ν v) 0 1 * pt.2 ≠ 0 := fun v => by
    have := hCoeffBound15.2 v
    simp only [chartMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    intro h
    apply this
    linarith
  let E : ArithmeticModel.IntegralSupportData w.A k := ZeroEstimates.integerExpansionData (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v))
    (pairwise_chart_det_ne_zero hν) y N hy hf (Finset.univ.sup fun v => matrixHeight (chartMatrix (ν v)))
    (fun v => Finset.le_sup (f := fun v => matrixHeight (chartMatrix (ν v))) (Finset.mem_univ v))
  have hoff : E.IsAdapted (intPairToRat pt) := ZeroEstimates.isAdapted_of_coprime_off_rows (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) hp hDenomNe y N hy
  have hE : chartData hν y N hy = E.toData2 := rfl
  have hRadiusLe7 : (E.degree2 : ℝ) = k * N :=
    ZeroEstimates.integer_expansion_size_eq (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) y N hy
  have key := w.additionLawsExistIff.evaluationDegree E pt hp hoff
  have hq : ((pt.1 : ℚ), (pt.2 : ℚ)) = intPairToRat pt := rfl
  rw [hE, hq, LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 hoff]
  refine ⟨ArithmeticModel.finite_basic_data_fiber E.toData2 hf (intPairToRat pt), ?_⟩
  rw [hRadiusLe7] at key
  exact key

private theorem exists_integer_step_approx_normalize_trunc {z r u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {G D e o : ℝ}
    (hr : IsRat w.d r G D) (hDistRZ : dist r z ≤ e) (hu : IsBoundedBy u (R / t)) (hDistUZ : dist u z ≤ o) :
    ∃ y, w.A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y (2 * R + 1) ∧ w.d.D y ≤ t * D ∧
      dist (LocalModels.normalizeTrunc R (t • z)) y ≤ 3 + 3 * (t * e) + 2 * (t * o) := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hs := ZeroEstimates.IsRat.smul4 hr t
  have hc := IsRat.truncate2 w.additionLawsExistIff hs (R : ℝ≥0)
  set c := (t • r).truncate2 (R : ℝ≥0) with hcEq
  set m := |c.mean2| with hmEq2
  have hcR : IsBoundedBy c R := by simpa using is_bounded_by_of_supported_in (Filtration2.truncate_supportedIn (t • r) (R : ℝ≥0))
  have hMLeR : m ≤ R := (IsBoundedBy.norm_le_of_boundedBy hcR hm).2
  have hW : c.center2.SupportedIn ((R : ℝ≥0) + m) := supported_in_of_is_bounded_by hc.range
  obtain ⟨y, hfy, hYBound29, hDBound22, hdy⟩ := AuxiliaryTheory.GrowthScaleModels.ScaleAssembly.exists_scaled_step_approx w.d hc.fin hW 1
  rw [one_smul] at hdy
  have hce : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ + 1 ≤ 2 * R + 1 := by
    have : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ ≤ 2 * R := by
      apply Nat.ceil_le.2
      push_cast
      linarith
    omega
  have hzr : dist (t • z) (t • r) ≤ t * e := by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hDistRZ t.2
  have hzu : dist (t • z) (t • u) ≤ t * o := by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hDistUZ t.2
  have a1 : dist (LocalModels.normalizeTrunc R (t • z)) ((t • z).truncate2 (R : ℝ≥0)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • z).truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    rw [dist_comm]
    exact h1
  have a2 : dist ((t • z).truncate2 (R : ℝ≥0)) c ≤ t * e := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • z) (t • r)
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hzr
  have hMeanZero : (t • r).mean2 = 0 := hs.mean
  have a3 : dist c c.center2 ≤ 2 * (t * e + t * o) := by
    rw [AuxiliaryTheory.GrowthScaleModels.FiltrationApproximation.dist_centered_eq_abs_first_moment hm]
    have h1 := Filtration2.abs_degree_sub_le_dist hm c (t • r)
    rw [hMeanZero, sub_zero] at h1
    have h2 := Filtration2.dist_truncate_le_two_mul (x := t • r) (supported_in_smul_of_is_bounded_by_div ht hu)
    have h3 : dist (t • r) (t • u) ≤ t * e + t * o := by
      calc dist (t • r) (t • u) ≤ dist (t • r) (t • z) + dist (t • z) (t • u) := dist_triangle _ _ _
        _ ≤ t * e + t * o := by rw [dist_comm (t • r)]; linarith
    rw [dist_comm] at h1
    linarith
  have hDistLe : dist c.center2 y ≤ 2 := by rw [dist_comm]; exact hdy
  refine ⟨y, hfy, is_integer_step_mono3 hYBound29 hce, ?_, ?_⟩
  · calc w.d.D y ≤ (1 : ℝ≥0) * w.d.D c.center2 := hDBound22
      _ ≤ t * D := by simpa using hc.ht
  · have := dist_triangle4 (LocalModels.normalizeTrunc R (t • z)) ((t • z).truncate2 (R : ℝ≥0)) c y
    have := dist_triangle c c.center2 y
    linarith

private theorem scaled_degree_le_pow {k t G a N Hn h S D : ℝ} (hOneLe29 : 1 ≤ k) (hka : k ≤ a) (haG : a ≤ G)
    (hG : 216010 ≤ G) (hMulTLeOne : 1 ≤ t) (hNPos7 : 0 ≤ N) (hN : N ≤ 3 * G ^ 4) (hHnNonneg : 0 ≤ Hn) (hHnLe2 : Hn ≤ 2 * G)
    (hHPos2 : 0 ≤ h) (hh : h ≤ a) (hS : S ≤ k * t * G ^ 20)
    (hD : D ≤ S + (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N))) :
    3 * ((k * t)⁻¹ * D) ≤ G ^ 30 := by
  have hOneLeG : 1 ≤ G := by linarith
  have hGNonneg : 0 ≤ G := by linarith
  have hCardNe2 : 0 ≤ k := by linarith
  have hOneLeKT : 1 ≤ k * t := by nlinarith
  have hKTPos : 0 < k * t := by linarith
  have hKLeG : k ≤ G := hka.trans haG
  have hHLeG : h ≤ G := hh.trans haG
  have hKNNonneg : 0 ≤ k * N := mul_nonneg hCardNe2 hNPos7
  have hKNLe : k * N ≤ 3 * G ^ 5 := by
    calc k * N ≤ G * (3 * G ^ 4) := mul_le_mul hKLeG hN hNPos7 hGNonneg
      _ = 3 * G ^ 5 := by ring
  have hKNSqLe : (k * N) ^ 2 ≤ 9 * G ^ 10 := by
    calc (k * N) ^ 2 ≤ (3 * G ^ 5) ^ 2 := pow_le_pow_left₀ hKNNonneg hKNLe 2
      _ = 9 * G ^ 10 := by ring
  have hP1 : (k * N) ^ 2 * h ≤ 9 * G ^ 11 := by
    calc (k * N) ^ 2 * h ≤ (9 * G ^ 10) * G := mul_le_mul hKNSqLe hHLeG hHPos2 (by positivity)
      _ = 9 * G ^ 11 := by ring
  have hP2 : 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 216000 * G ^ 16 := by
    have e1 : 2 * Hn * (k * N) ≤ 2 * (2 * G) * (3 * G ^ 5) :=
      mul_le_mul (by linarith) hKNLe hKNNonneg (by positivity)
    calc 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 2000 * (9 * G ^ 10) * (2 * (2 * G) * (3 * G ^ 5)) := by
          gcongr
      _ = 216000 * G ^ 16 := by ring
  have hGPowLe : G ^ 11 ≤ G ^ 16 := pow_le_pow_right₀ hOneLeG (by norm_num)
  have hConstLeG : 216009 * G ^ 16 ≤ G ^ 20 := by
    have : G ^ 20 = G ^ 4 * G ^ 16 := by ring
    have h4 : 216009 ≤ G ^ 4 := le_trans (by linarith) (le_self_pow₀ hOneLeG (by norm_num : 4 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hSixLe : 6 * G ^ 20 ≤ G ^ 30 := by
    have : G ^ 30 = G ^ 10 * G ^ 20 := by ring
    have hSixLeG : 6 ≤ G ^ 10 := le_trans (by linarith) (le_self_pow₀ hOneLeG (by norm_num : 10 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right hSixLeG (by positivity)
  set P := (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) with hPEq
  have hP0 : 0 ≤ P := by positivity
  have hPLe : P ≤ 216009 * G ^ 16 := by linarith
  have hDLe : D ≤ k * t * G ^ 20 + P := by linarith
  have hInvMulLe : (k * t)⁻¹ * P ≤ P := by
    rw [inv_mul_le_iff₀ hKTPos]
    nlinarith
  have hfin : (k * t)⁻¹ * D ≤ 2 * G ^ 20 := by
    calc (k * t)⁻¹ * D ≤ (k * t)⁻¹ * (k * t * G ^ 20 + P) :=
          mul_le_mul_of_nonneg_left hDLe (inv_nonneg.2 hKTPos.le)
      _ = G ^ 20 + (k * t)⁻¹ * P := by field_simp
      _ ≤ 2 * G ^ 20 := by linarith
  linarith


theorem transfer_certificate_of_scaled_lift {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (hKLe17 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (hCoeffBound15 : admissiblePoint ν pt) (hBounds16 : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (hTLeG2 : (t : ℝ) ≤ sc.G) (R : ℕ) (hRLe11 : (R : ℝ) ≤ sc.G ^ 4)
    (z : Fin k → StructuralData w Γ) {o : ℝ} (ho : ∀ v, HasUniformBoundedApproximation (z v) (R / t) o)
    (hz : ∀ v, TransferCertificate.HasUniformPathApproximation (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) :
    TransferCertificate.HasUniformPathApproximation (StructuralData.smul 3 (averagedStructuralData hν pt t R z)) (sc.G ^ 4) (sc.G ^ 30) (3 * (3 * o + 20 / sc.T)) := by
  classical
  intro X hX
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  obtain ⟨hHundredLeT, -, -⟩ := hScaled8
  have hTLarge : (216010 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (216010 : ℝ) ≤ 10 ^ 6)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 6 ≤ 5000))) hHundredLeT
  clear hHundredLeT
  have hCardNe2 : 0 < k := by omega
  have hKPos : (0 : ℝ) < k := by exact_mod_cast hCardNe2
  have hTPos2 : (0 : ℝ) < (t : ℝ) := by linarith
  have hScalarCondition : (0 : ℝ≥0) < t := by exact_mod_cast hTPos2
  choose r hr hDistRZ using fun v => hz v X hX
  choose u hu hDistUZ using fun v => ho v X hX
  have hONonneg : 0 ≤ o := le_trans dist_nonneg (hDistUZ ⟨0, hCardNe2⟩)
  choose y hfy hYBound29 hDBound22 hdy using fun v => exists_integer_step_approx_normalize_trunc hScalarCondition (hr v) (hDistRZ v) (hu v) (hDistUZ v)
  obtain ⟨hIsRat, hClose⟩ := chart_generic_fiber_finite_and_degree_le hν hCoeffBound15 y (2 * R + 1) hYBound29 hfy
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    obtain ⟨hg, -⟩ := hCoeffBound15
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D', hD'⟩ : ∃ D', D' = chartData hν y (2 * R + 1) hYBound29 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = truncatedChartData hν t R z X := ⟨_, rfl⟩
  rw [← hD'] at hIsRat hClose
  have hFiberGraded : LocalModels.IsIntegerStep (D'.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) D'.degree2 := LocalModels.Data2.supportFiltration_eval_boundedBy D' hPtNeZero
  have hRadiusLe7 : (D'.degree2 : ℝ) = k * ((2 * R + 1 : ℕ) : ℝ) := by
    rw [hD']
    exact ZeroEstimates.integer_expansion_size_eq (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) y _ hYBound29
  have hCentered := IsRat.center2 w.additionLawsExistIff hIsRat (ZeroEstimates.bounded_of_integerStep2 hFiberGraded)
  have hScaledRat := ZeroEstimates.IsRat.smul4 hCentered (((k : ℝ≥0) * t)⁻¹)
  have hScaleThree := ZeroEstimates.IsRat.smul4 hScaledRat 3
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have hcoe : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  have hKTPos : (0 : ℝ) < k * t := mul_pos hKPos hTPos2
  have hG : (216010 : ℝ) ≤ sc.G := by linarith
  have hOneLeGPow : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨_, hScaleThree.mono ?_ ?_, ?_⟩
  · rw [hcoe, h3]
    have hMeanLe : |(D'.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).mean2| ≤ D'.degree2 :=
      (IsBoundedBy.norm_le_of_boundedBy (ZeroEstimates.bounded_of_integerStep2 hFiberGraded) hm).2
    have hRNonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    calc 3 * (((k : ℝ) * t)⁻¹ * ((D'.degree2 : ℝ) + |(D'.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).mean2|))
        ≤ 3 * (((k : ℝ) * t)⁻¹ * (2 * (k * (2 * R + 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hKTPos.le)
          rw [hRadiusLe7] at hMeanLe ⊢
          push_cast at hMeanLe ⊢
          linarith
      _ = 6 * (2 * R + 1) / t := by field_simp; ring
      _ ≤ sc.G ^ 4 := by
          rw [div_le_iff₀ hTPos2]
          have : sc.G ^ 4 * 18 ≤ sc.G ^ 4 * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  · rw [hcoe, h3]
    set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with ha
    have hALeT : a ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have haG : a ≤ sc.G := by linarith
    have hsup : ((Finset.univ.sup fun v => matrixHeight (chartMatrix (ν v)) : ℕ) : ℝ) ≤ 2 * sc.G := by
      obtain ⟨v, -, hSupEq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
        ⟨⟨0, hCardNe2⟩, Finset.mem_univ _⟩ fun v => matrixHeight (chartMatrix (ν v))
      rw [hSupEq]
      have h1 : ((matrixHeight (chartMatrix (ν v)) : ℕ) : ℝ) ≤ ((1 + (ν v).natAbs : ℕ) : ℝ) := by
        exact_mod_cast matrix_height_chart_matrix_le (ν v)
      have h2 : (((ν v).natAbs : ℕ) : ℝ) = |(ν v : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast at h1
      rw [h2] at h1
      have := hBounds16.1 v
      linarith
    have hHtNonneg : 0 ≤ ht pt := by unfold ht; exact Real.log_natCast_nonneg _
    have hHtLe : ht pt ≤ a := by
      unfold ht
      refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
      have h1 : (((pt.1).natAbs : ℕ) : ℝ) = |(pt.1 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (((pt.2).natAbs : ℕ) : ℝ) = |(pt.2 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [Nat.cast_max, h1, h2]
      exact max_le hBounds16.2.1 hBounds16.2.2
    have hS : ∑ v, w.d.D (y v) ≤ k * t * sc.G ^ 20 := by
      calc ∑ v, w.d.D (y v) ≤ ∑ _v : Fin k, (t : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => hDBound22 v
        _ = k * t * sc.G ^ 20 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hN : (((2 * R + 1 : ℕ) : ℕ) : ℝ) ≤ 3 * sc.G ^ 4 := by push_cast; linarith
    have hLogLe : Real.log (2 * ((Finset.univ.sup fun v => matrixHeight (chartMatrix (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) ≤ 2 * ((Finset.univ.sup fun v => matrixHeight (chartMatrix (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := Real.log_le_self (by positivity)
    have hDBound : w.d.D (D'.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 * ht pt + 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 *
        (2 * ((Finset.univ.sup fun v => matrixHeight (chartMatrix (ν v)) : ℕ) : ℝ) * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) := by
      refine hClose.trans ?_
      have : 0 ≤ 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      nlinarith
    exact scaled_degree_le_pow (by exact_mod_cast (by omega : 1 ≤ k)) hKLe17 haG hG (by linarith) (Nat.cast_nonneg _) hN
      (Nat.cast_nonneg _) hsup hHtNonneg hHtLe hS hDBound
  · have hY : (StructuralData.smul 3 (averagedStructuralData hν pt t R z)).Y X =
        (3 : ℝ≥0) • (((k : ℝ≥0) * t)⁻¹ • (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2) := by
      rw [hD]; rfl
    have hgg : D'.g = D.g := by rw [hD', hD]; rfl
    have hZEq : ∀ v, D'.z v = y v := fun v => by rw [hD']; rfl
    have hDZEq : ∀ v, D.z v = LocalModels.normalizeTrunc R (t • (z v).Y X) := fun v => by rw [hD]; rfl
    have hDistApply := LocalModels.dist_supportFiltration_eval_le D' D hgg _ hPtNeZero
    have hDistSumLe : ∑ v, dist (D'.z v) (D.z v) ≤ k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
      calc _ ≤ ∑ _v : Fin k, (3 + 3 * ((t : ℝ) * (1 / sc.T)) + 2 * ((t : ℝ) * o)) :=
            Finset.sum_le_sum fun v _ => by rw [hZEq, hDZEq, dist_comm]; exact hdy v
        _ = k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hTriangle := Filtration2.dist_truncation_le hm (D'.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
    rw [hY, AuxiliaryTheory.MetricCone.dist_smul_smul, AuxiliaryTheory.MetricCone.dist_smul_smul, hcoe, h3]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3)
    have hTPos : (0 : ℝ) < sc.T := by linarith
    have e1 : ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) = 3 / t + 3 / sc.T + 2 * o := by
      field_simp
    have e2 : (3 : ℝ) / t ≤ 3 / sc.T := div_le_div_of_nonneg_left (by norm_num) hTPos htT
    have hInvTNonneg : (0 : ℝ) ≤ 1 / sc.T := by positivity
    calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) :=
          mul_le_mul_of_nonneg_left (hTriangle.trans (hDistApply.trans hDistSumLe)) (inv_nonneg.2 hKTPos.le)
      _ ≤ 3 * o + 20 / sc.T := by
          rw [e1]
          have : (3 : ℝ) / sc.T + 3 / sc.T ≤ 20 / sc.T := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hTPos.le
          linarith


end ZetaTheory.Full2.LiftTransferCertificate
