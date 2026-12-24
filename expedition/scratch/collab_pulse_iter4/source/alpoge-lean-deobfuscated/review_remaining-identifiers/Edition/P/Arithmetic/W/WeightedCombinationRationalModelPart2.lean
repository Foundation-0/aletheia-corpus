/- Reading edition
Combines witness lifts, reduction estimates, line bounds, and numerical slack to construct
a rational model approximating weighted combinations at most good primes.
-/

import P.Arithmetic.A.AllLevelsApproximationAssembly
import P.Arithmetic.I.IntegerStepLiftsOfLevelWitnessesPart2
import P.PrimeCoordinates.S.ScaleGenericFiberNodeEstimates
import P.PrimeCoordinates.R.RationalLiftsOfSplitLevelSteps

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex shiftedStep nodeIntegralSupportData)
open ArithmeticCore.Scales (logT tOfScale etaOfScale invLogPow residueRatio)

namespace weightedModelOfEstimates

theorem coe_total_weight (t : ℝ) : (total_layout_size_le t : ℝ) = 2 + (ceilSeventhPower t : ℝ) / 2 := by
  simp [total_layout_size_le]

theorem card_le_pow_two_of_fixed_squares {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((ceilSeventhPower t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (ceilSeventhPower t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 13 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 7 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 7 * t ^ 13 := by ring
  push_cast
  nlinarith

theorem sum_two_add_weight_mul (H : ℕ) (c : ℝ) :
    ∑ v : Fin (H + 2), (2 + (exists_rounded_average v : ℝ) * c) = 2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, levelWitnessLift.sum_eq_two_add_half]
  simp
  ring

theorem mul_defect_le_of_scaled_bound {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a) (hL : S - N ≤ L)
    (hB : a * L ≤ B) (hB0 : 0 ≤ B) : N * (S - N) ≤ T * B := by
  rcases le_total (S - N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc N * (S - N) ≤ (T * a) * L := mul_le_mul (by linarith) hL h (by positivity)
      _ = T * (a * L) := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_left hB hT

theorem weighted_sum_le_total_mul_add {H r ν : ℝ} (hH : 0 ≤ H) (hr : r ≤ ν + 5) :
    2 * (H + 2) + (2 + H / 2) * r ≤ (2 + H / 2) * (ν + 14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 + H / 2 by positivity)]

theorem add_two_mul_add_le_fourth_pow {H R l : ℝ} (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2) (hSizePos2 : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 := mul_le_mul hk hR hSizePos2 (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 3 by positivity)
  nlinarith

theorem weighted_degree_sum_le_fourth_pow {T c l J D₁ D₂ : ℝ} (hSizeNonneg2 : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (hDFirst : D₁ ≤ J ^ 2 / 2) (hDSecond : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (hSeventhPowLeJ : l ^ 7 ≤ J) : T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have hLeSeventhPow : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hIndexJ : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans hSeventhPowLeJ
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right hIndexJ (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have hJFourthPow : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem degree_le_weighted_budget {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (hOneLeTC : 1 ≤ T * c) (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := LevelStepLifting.add_powers_le_power_sum_succ hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) hOneLeTC
  have hScaledByTC := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end weightedModelOfEstimates

open weightedModelOfEstimates in
theorem approximate_weighted_sum : weightedModelOfEstimates := by
  intro hWidthParamsExist toClassWord red lines sectionMassDefect hParamsEstimate K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ hLogLt he₁ he₂ hDFirst hDSecond
  obtain ⟨hT, hWidthAux, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ tOfScale s := (ArithmeticCore.Scales.le_T_of_le_million le_rfl).trans hT
  have hl : tOfScale s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans hWidthAux
  have t1 : (1 : ℝ) ≤ tOfScale s := by linarith
  have hLamLowerBound : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := ArithmeticCore.Scales.eventually_scale_iff.1 ArithmeticCore.Scales.eventually_unitIntervalModel s hW.ok
  have hApproxAtScale := ArithmeticCore.Scales.eventually_scale_iff.1 (ArithmeticCore.Scales.eventually_goodPrimeCount_pos (C₀ := 10) le_rfl) s hW.ok
  have hSeventhPowLeJ : s.lam ^ 7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.be_lower_bound; omega)).trans hbe
  have hLeSeventhPow : s.lam ≤ s.lam ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have hIndexJ : 10 ^ 6 ≤ s.J := by linarith
  have hk : ((ceilSeventhPower (tOfScale s) + 2 : ℕ) : ℝ) ≤ s.lam := card_le_pow_two_of_fixed_squares ht hl
  have hk' : (ceilSeventhPower (tOfScale s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have hSizeNonneg2 : (total_layout_size_le (tOfScale s) : ℝ) = 2 + (ceilSeventhPower (tOfScale s) : ℝ) / 2 := coe_total_weight _
  have hSplitNonneg : (0 : ℝ) ≤ ceilSeventhPower (tOfScale s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (etaOfScale s) s.lam := hw.lamLower
  have hLoLeLam : lo (etaOfScale s) s.lam ≤ s.lam := hw.lo_le
  have hOneLeLayoutMulLo : 1 ≤ (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam := by rw [hSizeNonneg2]; nlinarith
  obtain ⟨y, z, R, r, hR, hV, hDz, hControlledApprox⟩ := toClassWord U hA hW hj hDFirst hDSecond
  choose hf hz hAbsLeTwoK hy hzy hCoeff3 using hV
  have hSumDLeJFourth : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (weighted_degree_sum_le_fourth_pow (by rw [hSizeNonneg2]; positivity)
    (by rw [hSizeNonneg2]; linarith) (by linarith) hLoLeLam hDFirst hDSecond (by linarith) hSeventhPowLeJ)
  have hReductionBound := red z R Q hf hz hA hW.ok hQ hk hR hLogLt hSumDLeJFourth
  obtain ⟨hFiberEstimate, hFiberAux⟩ := LevelStepLifting.integer_step_fiber_estimate hA hf hz hQ hAbsLeTwoK
  obtain ⟨_, rfl, hApproxTwo⟩ := ArithmeticCore.Scales.eventually_generic_fiber_degree_le hA 2
  have hSplitAddTwoLeLamSq : ((ceilSeventhPower (tOfScale s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 := hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := ArithmeticCore.Scales.eventually_scale_iff.1 hApproxTwo s hW.ok (nodeIntegralSupportData z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl hSplitAddTwoLeLamSq hR
  generalize (nodeIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1)) = h₀ at hFiberEstimate hFiberAux hhf hReductionBound
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q * (norm2 h₀.centerByFirstMoment * (∑ v, norm2 (z v).centerByFirstMoment - norm2 h₀.centerByFirstMoment)) + s.lam ^ 15
    at hhf
  push_cast at hFiberEstimate
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (LevelStepLifting.error_nonneg U.hApproxFirst hApproxAtScale) (LevelStepLifting.error_nonneg U.lift₂ hApproxAtScale)
  have hInvLogPowLeTenth : invLogPow s 5 ≤ 10⁻¹ := by
    have h1 : (tOfScale s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.invLambdaPow 1 ≤ 10⁻¹ := by
    rw [Sc.invLambdaPow, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, hGrowthData, hGrowthAux⟩ := (hControlledApprox.conj2 hReductionBound).exists_of_lt_one (by linarith) hApproxAtScale
  have hWidthParams := hWidthParamsExist hW p
  have hEpsSmall : ε₁ + ε₂ ≤ 2 * (tOfScale s)⁻¹ ^ 5 := by
    have hInvLogPowEq : invLogPow s 5 = (tOfScale s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, hParamsAux, hParamsBound⟩ := hParamsEstimate hWidthParams hj hε0 hEpsSmall
  have hLineEstimate := (lines (𝒮 p) hWidthParams hj (U.exists_uniform_multiplier_of_lifts p)).2
  have hSectionMassDefect := sectionMassDefect (r := r) (r₀ := 2) (fun v => A.reduceFiltration p.1 (y v)) (fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment) (Q : ℤ)
    hWidthParams hν hLineEstimate hParamsAux fun v => ⟨(reduce_firstMoment_and_norm p.1 (y v)).2.trans (hy v), (hGrowthData v).trans (by linarith),
      (reduce_firstMoment_and_norm p.1 _).1.trans (Filtration2.firstMoment_centerByFirstMoment (mass_sub_eq_one A) _),
      by rw [← ArithmeticModel.reduce_smul]; exact (lipschitz_reduce p.1 _ _).trans (hCoeff3 v)⟩
  have hr : r ≤ lineNorm (etaOfScale s) s.lam j + (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : norm2 (A.reduceFiltration p.1 (y 0)) ≤ dist (A.reduceFiltration p.1 (y 0)) ((𝒮 p).pushforward (U.x p 0)) + norm2 ((𝒮 p).pushforward (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : norm2 ((𝒮 p).pushforward (U.x p 0)) = lineNorm (etaOfScale s) s.lam j := (hLineEstimate _).1
    rw [(reduce_firstMoment_and_norm p.1 (y 0)).2, hy 0] at h1
    linarith [hGrowthData 0]
  have hS : ∑ v, norm2 (z v).centerByFirstMoment ≤ 2 * ((ceilSeventhPower (tOfScale s) : ℝ) + 2) + (2 + (ceilSeventhPower (tOfScale s) : ℝ) / 2) * r := by
    rw [← sum_two_add_weight_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : norm2 (z v).centerByFirstMoment ≤ dist (z v).centerByFirstMoment (exists_rounded_average v • y v) + norm2 (exists_rounded_average v • y v) := dist_triangle _ _ _
    rw [normOf_smul, hy v] at h1
    linarith [hCoeff3 v]
  have hza : ∑ v, dist (A.reduceFiltration p.1 (z v)) (A.reduceFiltration p.1 (z v).centerByFirstMoment) ≤ 2 * ((ceilSeventhPower (tOfScale s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (LevelStepLifting.dist_reduce_centered_le p.1 _ _).trans (by rw [dist_self]; linarith [hAbsLeTwoK v])
  have hD := (LevelStepLifting.dist_reduce_centered_le p.1 h₀ _).trans (add_le_add hFiberEstimate ((hGrowthAux fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment).trans
    (add_le_add hza le_rfl)))
  have hReducedNormLe : norm2 (fiberInterpInt p.1 (negatedNodeIndex _) (fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment) (Q : ℤ)) ≤
      norm2 h₀.centerByFirstMoment + dist (A.reduceFiltration p.1 h₀.centerByFirstMoment) (fiberInterpInt p.1 (negatedNodeIndex _) (fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment) (Q : ℤ)) := by
    have h1 := dist_triangle (fiberInterpInt p.1 (negatedNodeIndex _) (fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment) (Q : ℤ)) (A.reduceFiltration p.1 h₀.centerByFirstMoment) 0
    have h2 : dist (A.reduceFiltration p.1 h₀.centerByFirstMoment) 0 = norm2 h₀.centerByFirstMoment := (reduce_firstMoment_and_norm p.1 _).2
    have h3 := dist_comm (fiberInterpInt p.1 (negatedNodeIndex _) (fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment) (Q : ℤ)) (A.reduceFiltration p.1 h₀.centerByFirstMoment)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, norm2 (A.reduceFiltration p.1 (z v).centerByFirstMoment) = ∑ v, norm2 (z v).centerByFirstMoment :=
    Finset.sum_congr rfl fun v _ => (reduce_firstMoment_and_norm p.1 _).2
  rw [hsa] at hSectionMassDefect
  have hLineSumEstimate : normDefectBound (tOfScale s) (etaOfScale s) s.lam (lineNorm (etaOfScale s) s.lam j) (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((ceilSeventhPower (tOfScale s) : ℝ) + 2) =
      normDefectBound (tOfScale s) (etaOfScale s) s.lam (lineNorm (etaOfScale s) s.lam j) (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold normDefectBound
    ring
  have hdiff : ∑ v, norm2 (z v).centerByFirstMoment - norm2 h₀.centerByFirstMoment ≤
      normDefectBound (tOfScale s) (etaOfScale s) s.lam (lineNorm (etaOfScale s) s.lam j) (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ total_layout_size_le (tOfScale s) := by rw [hSizeNonneg2]; positivity
  have hLoNonneg : 0 ≤ lo (etaOfScale s) s.lam := by linarith
  have hX : ∑ v, norm2 (z v).centerByFirstMoment ≤ total_layout_size_le (tOfScale s) * (lineNorm (etaOfScale s) s.lam j + lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [hSizeNonneg2]
    have := weighted_sum_le_total_mul_add hSplitNonneg (show r ≤ lineNorm (etaOfScale s) s.lam j + lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 5 by linarith)
    linarith
  have hEtaTermNonneg : 0 ≤ windowLogWidth (etaOfScale s) := by linarith [hw.hLowerLe, hw.pos]
  have hLayoutLoProdEq : (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam * residueRatio s =
      total_layout_size_le (tOfScale s) * ((1 + 3 / √(tOfScale s)) * lo (etaOfScale s) s.lam ^ 2 * windowLogWidth (etaOfScale s)) := by
    rw [ArithmeticCore.Scales.residueRatio]
    ring
  have hfac : norm2 h₀.centerByFirstMoment * (∑ v, norm2 (z v).centerByFirstMoment - norm2 h₀.centerByFirstMoment) ≤ total_layout_size_le (tOfScale s) * lo (etaOfScale s) s.lam * residueRatio s := by
    rw [hLayoutLoProdEq]
    refine mul_defect_le_of_scaled_bound dist_nonneg hT (by have := mul_nonneg hLoNonneg hε0; linarith) hX hdiff hParamsBound (by positivity)
  have hLogScaledFactor := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.centerByFirstMoment, hFiberAux.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact add_two_mul_add_le_fourth_pow hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact degree_le_weighted_budget le_rfl hDz hLogScaledFactor hOneLeLayoutMulLo (by linarith)
  · refine (hControlledApprox.conj2 hReductionBound).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : ceilSeventhPower (tOfScale s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((hLeSeventhPow.trans hSeventhPowLeJ).trans (this.trans q.2.1))
    have hc := LevelStepLifting.nodeIndex_cast_injective (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [TowerTransport.pushforward_integer_family_operation _ hc]
    have h4 : ∑ v, dist (A.reduceFiltration q.1 (z v)) ((𝒮 q).pushforward (exists_rounded_average v • U.x q v)) ≤
        2 * ((ceilSeventhPower (tOfScale s) : ℝ) + 2) + (2 + (ceilSeventhPower (tOfScale s) : ℝ) / 2) * (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_two_add_weight_mul]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [TowerTransport.pushforward_smul]
      have d1 := dist_triangle (A.reduceFiltration q.1 (z v)) (exists_rounded_average v • A.reduceFiltration q.1 (y v)) (exists_rounded_average v • (𝒮 q).pushforward (U.x q v))
      rw [MetricCone.dist_smul_smul] at d1
      have d2 : dist (A.reduceFiltration q.1 (z v)) (exists_rounded_average v • A.reduceFiltration q.1 (y v)) ≤ 2 := by
        rw [← ArithmeticModel.reduce_smul]
        exact (lipschitz_reduce q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (exists_rounded_average v))
      linarith
    have h5 := (LevelStepLifting.dist_reduce_centered_le q.1 h₀ _).trans (add_le_add hFiberEstimate ((h₂ fun v => (𝒮 q).pushforward (exists_rounded_average v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [hSizeNonneg2]
    have := weighted_sum_le_total_mul_add hSplitNonneg (le_refl (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end ArithmeticCore.E.PrimeLifting
