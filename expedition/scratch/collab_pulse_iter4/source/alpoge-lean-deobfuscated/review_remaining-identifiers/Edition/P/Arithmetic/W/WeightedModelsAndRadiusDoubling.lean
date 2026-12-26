/- Reading edition
Combines lifting, reduction, and norm defect estimates to construct weighted rational
models, then uses weighted averaging to obtain line fiber approximations and radius
doubling.
-/

import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2
import P.Arithmetic.W.WeightedInterpolationAndWitnessLifts
import P.PrimeCoordinates.G.GenericFiberDegreeAndPrimeAvoidance
import P.PrimeCoordinates.R.RationalLiftsOfSplitLevelSteps
import P.PrimeCoordinates.L.LevelStepBoxLawLifting

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex shiftedStep nodeIntegralSupportData)
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale invLogPow residueRatio)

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

theorem mul_defect_le_of_scaled_bound {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a)
    (hL : S - N ≤ L)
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
    (hDFirst : D₁ ≤ J ^ 2 / 2) (hDSecond : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (hLamPow : l ^ 7 ≤ J) :
        T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have hLeSeventhPow : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hIndexJ : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans hLamPow
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right hIndexJ (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have hPowFour4 : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem degree_le_weighted_budget {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (hOneLeTc : 1 ≤ T * c)
    (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := LevelStepLifting.add_powers_le_power_sum_succ hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) hOneLeTc
  have hScaledByTC := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end weightedModelOfEstimates

open weightedModelOfEstimates in
theorem approximate_weighted_sum : weightedModelOfEstimates := by
  intro width_params_exist hWidthAux red lines hSectionMassDefect hSectionAux K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ hLogBound28 he₁
      he₂ hDFirst hDSecond
  obtain ⟨hT, hExponent6, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ tOfScale s := (ArithmeticCore.Scale3.le_T_of_le_million le_rfl).trans hT
  have hl : tOfScale s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans hExponent6
  have t1 : (1 : ℝ) ≤ tOfScale s := by linarith
  have hLamLowerBound : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := ArithmeticCore.Scale3.eventually_scale_iff.1 ArithmeticCore.Scale3.eventually_unitIntervalModel s hW.ok
  have hApproxAtScale := ArithmeticCore.Scale3.eventually_scale_iff.1 (ArithmeticCore.Scale3.eventually_goodPrimeCount_pos (C₀ := 10) le_rfl) s hW.ok
  have hLamPow : s.lam ^ 7 ≤ s.J :=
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
  obtain ⟨y, z, R, r, hR, hV, hDz, controlled_approx_of_same_point⟩ := hWidthAux U hA hW hj hDFirst hDSecond
  choose hf hz hIntegralZero hy hzy hCoeff3 using hV
  have hSumDLeJFourth : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (weighted_degree_sum_le_fourth_pow (by rw [hSizeNonneg2]; positivity)
    (by rw [hSizeNonneg2]; linarith) (by linarith) hLoLeLam hDFirst hDSecond (by linarith) hLamPow)
  have hDistLe17 := red z R Q hf hz hA hW.ok hQ hk hR hLogBound28 hSumDLeJFourth
  obtain ⟨hFiberEstimate, hParam6⟩ := LevelStepLifting.integer_step_fiber_estimate hA hf hz hQ hIntegralZero
  obtain ⟨_, rfl, hScaleBound⟩ := ArithmeticCore.Scale3.eventually_generic_fiber_degree_le hA 2
  have hSplitLeLamSq : ((ceilSeventhPower (tOfScale s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 :=
      hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := ArithmeticCore.Scale3.eventually_scale_iff.1 hScaleBound s hW.ok (nodeIntegralSupportData z R hf hz) R Q hQ (fun _ => rfl)
      (fun _ => rfl) rfl hSplitLeLamSq hR
  generalize (nodeIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1)) = h₀ at hFiberEstimate hParam6 hhf hDistLe17
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q *
      (norm2 h₀.centerByFirstMoment * (∑ v, norm2 (z v).centerByFirstMoment - norm2 h₀.centerByFirstMoment)) + s.lam ^ 15
    at hhf
  push_cast at hFiberEstimate
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (LevelStepLifting.error_nonneg U.hApproxFirst hApproxAtScale)
      (LevelStepLifting.error_nonneg U.lift₂ hApproxAtScale)
  have hInvLogPowLeTenth : invLogPow s 5 ≤ 10⁻¹ := by
    have h1 : (tOfScale s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.invLambdaPow 1 ≤ 10⁻¹ := by
    rw [Sc.invLambdaPow, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, hGrowthData, hGrowthAux⟩ := (controlled_approx_of_same_point.conj2 hDistLe17).exists_of_lt_one (by linarith) hApproxAtScale
  have hWidthParams := width_params_exist hW p
  have hEpsSmall : ε₁ + ε₂ ≤ 2 * (tOfScale s)⁻¹ ^ 5 := by
    have hInvPow5 : invLogPow s 5 = (tOfScale s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, hParamsAux, hParamsBound⟩ := hSectionAux hWidthParams hj hε0 hEpsSmall
  have hLinesAux := (lines (𝒮 p) hWidthParams hj (U.exists_uniform_multiplier_of_lifts p)).2
  have hMassDefect := hSectionMassDefect (r := r) (r₀ := 2) (fun v => A.reduceFiltration p.1 (y v))
      (fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment) (Q : ℤ)
    hWidthParams hν hLinesAux hParamsAux fun v => ⟨(reduce_firstMoment_and_norm p.1 (y v)).2.trans (hy v),
        (hGrowthData v).trans (by linarith),
      (reduce_firstMoment_and_norm p.1 _).1.trans (Filtration2.firstMoment_centerByFirstMoment (mass_sub_eq_one A) _),
      by rw [← ArithmeticModel.reduce_smul]; exact (lipschitz_reduce p.1 _ _).trans (hCoeff3 v)⟩
  have hr : r ≤ lineNorm (etaOfScale s) s.lam j + (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : norm2 (A.reduceFiltration p.1 (y 0)) ≤ dist (A.reduceFiltration p.1 (y 0)) ((𝒮 p).pushforward (U.x p 0)) + norm2
        ((𝒮 p).pushforward (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : norm2 ((𝒮 p).pushforward (U.x p 0)) = lineNorm (etaOfScale s) s.lam j := (hLinesAux _).1
    rw [(reduce_firstMoment_and_norm p.1 (y 0)).2, hy 0] at h1
    linarith [hGrowthData 0]
  have hS : ∑ v, norm2 (z v).centerByFirstMoment ≤ 2 * ((ceilSeventhPower (tOfScale s) : ℝ) + 2) +
      (2 + (ceilSeventhPower (tOfScale s) : ℝ) / 2) * r := by
    rw [← sum_two_add_weight_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : norm2 (z v).centerByFirstMoment ≤ dist (z v).centerByFirstMoment (exists_rounded_average v • y v) + norm2 (exists_rounded_average v • y v) :=
        dist_triangle _ _ _
    rw [normOf_smul, hy v] at h1
    linarith [hCoeff3 v]
  have hza : ∑ v, dist (A.reduceFiltration p.1 (z v)) (A.reduceFiltration p.1 (z v).centerByFirstMoment) ≤
      2 * ((ceilSeventhPower (tOfScale s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (LevelStepLifting.dist_reduce_centered_le p.1 _ _).trans (by rw [dist_self]; linarith [hIntegralZero v])
  have hD := (LevelStepLifting.dist_reduce_centered_le p.1 h₀ _).trans
      (add_le_add hFiberEstimate ((hGrowthAux fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment).trans
    (add_le_add hza le_rfl)))
  have hReducedNormLe : norm2 (fiberInterpInt p.1 (negatedNodeIndex _) (fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment) (Q : ℤ)) ≤
      norm2 h₀.centerByFirstMoment + dist (A.reduceFiltration p.1 h₀.centerByFirstMoment)
              (fiberInterpInt p.1 (negatedNodeIndex _) (fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment) (Q : ℤ)) := by
    have h1 := dist_triangle (fiberInterpInt p.1 (negatedNodeIndex _) (fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment) (Q : ℤ))
        (A.reduceFiltration p.1 h₀.centerByFirstMoment) 0
    have h2 : dist (A.reduceFiltration p.1 h₀.centerByFirstMoment) 0 = norm2 h₀.centerByFirstMoment := (reduce_firstMoment_and_norm p.1 _).2
    have h3 := dist_comm (fiberInterpInt p.1 (negatedNodeIndex _) (fun v => A.reduceFiltration p.1 (z v).centerByFirstMoment) (Q : ℤ))
        (A.reduceFiltration p.1 h₀.centerByFirstMoment)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, norm2 (A.reduceFiltration p.1 (z v).centerByFirstMoment) = ∑ v, norm2 (z v).centerByFirstMoment :=
    Finset.sum_congr rfl fun v _ => (reduce_firstMoment_and_norm p.1 _).2
  rw [hsa] at hMassDefect
  have hScaleCondition : normDefectBound (tOfScale s) (etaOfScale s) s.lam (lineNorm (etaOfScale s) s.lam j)
      (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((ceilSeventhPower (tOfScale s) : ℝ) + 2) =
      normDefectBound (tOfScale s) (etaOfScale s) s.lam (lineNorm (etaOfScale s) s.lam j)
          (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold normDefectBound
    ring
  have hdiff : ∑ v, norm2 (z v).centerByFirstMoment - norm2 h₀.centerByFirstMoment ≤
      normDefectBound (tOfScale s) (etaOfScale s) s.lam (lineNorm (etaOfScale s) s.lam j)
          (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ total_layout_size_le (tOfScale s) := by rw [hSizeNonneg2]; positivity
  have hLoNonneg : 0 ≤ lo (etaOfScale s) s.lam := by linarith
  have hX : ∑ v, norm2 (z v).centerByFirstMoment ≤ total_layout_size_le (tOfScale s) *
      (lineNorm (etaOfScale s) s.lam j + lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [hSizeNonneg2]
    have := weighted_sum_le_total_mul_add hSplitNonneg (show r ≤ lineNorm (etaOfScale s) s.lam j + lo (etaOfScale s) s.lam *
        (ε₁ + ε₂) + 5 by linarith)
    linarith
  have hEtaTermNonneg : 0 ≤ windowLogWidth (etaOfScale s) := by linarith [hw.hLowerLe, hw.pos]
  have hRatioEq24 : (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam * residueRatio s =
      total_layout_size_le (tOfScale s) * ((1 + 3 / √(tOfScale s)) * lo (etaOfScale s) s.lam ^ 2 * windowLogWidth (etaOfScale s)) := by
    rw [ArithmeticCore.Scale3.residueRatio]
    ring
  have hfac : norm2 h₀.centerByFirstMoment * (∑ v, norm2 (z v).centerByFirstMoment - norm2 h₀.centerByFirstMoment) ≤
      total_layout_size_le (tOfScale s) * lo (etaOfScale s) s.lam * residueRatio s := by
    rw [hRatioEq24]
    refine mul_defect_le_of_scaled_bound dist_nonneg hT (by have := mul_nonneg hLoNonneg hε0; linarith) hX hdiff hParamsBound
        (by positivity)
  have hLogScaledFactor := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.centerByFirstMoment, hParam6.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact add_two_mul_add_le_fourth_pow hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact degree_le_weighted_budget le_rfl hDz hLogScaledFactor hOneLeLayoutMulLo (by linarith)
  · refine (controlled_approx_of_same_point.conj2 hDistLe17).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : ceilSeventhPower (tOfScale s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((hLeSeventhPow.trans hLamPow).trans (this.trans q.2.1))
    have hc := LevelStepLifting.nodeIndex_cast_injective (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [TowerTransport.pushforward_integer_family_operation _ hc]
    have h4 : ∑ v, dist (A.reduceFiltration q.1 (z v)) ((𝒮 q).pushforward (exists_rounded_average v • U.x q v)) ≤
        2 * ((ceilSeventhPower (tOfScale s) : ℝ) + 2) + (2 + (ceilSeventhPower (tOfScale s) : ℝ) / 2) *
            (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_two_add_weight_mul]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [TowerTransport.pushforward_smul]
      have d1 := dist_triangle (A.reduceFiltration q.1 (z v)) (exists_rounded_average v • A.reduceFiltration q.1 (y v))
          (exists_rounded_average v • (𝒮 q).pushforward (U.x q v))
      rw [MetricCone.dist_smul_smul] at d1
      have d2 : dist (A.reduceFiltration q.1 (z v)) (exists_rounded_average v • A.reduceFiltration q.1 (y v)) ≤ 2 := by
        rw [← ArithmeticModel.reduce_smul]
        exact (lipschitz_reduce q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (exists_rounded_average v))
      linarith
    have h5 := (LevelStepLifting.dist_reduce_centered_le q.1 h₀ _).trans
        (add_le_add hFiberEstimate ((h₂ fun v => (𝒮 q).pushforward (exists_rounded_average v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [hSizeNonneg2]
    have := weighted_sum_le_total_mul_add hSplitNonneg (le_refl (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end ArithmeticCore.E.Lifting6

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex shiftedStep)
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale invLogPow residueRatio)

namespace fiberApproxOfModelAndAverage

theorem half_le_lo {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem normalization_error_le_half {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ inductionError t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (half_le_lo t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ inductionError t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [inductionError, pow_succ, div_eq_mul_inv]
    gcongr
  have hPowFour4 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have hSmall : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have hInvPow5 : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end fiberApproxOfModelAndAverage

open fiberApproxOfModelAndAverage in
theorem approximate_fibre : fiberApproxOfModelAndAverage := by
  intro width_params_exist hSaturated hProjBound K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hWeightBound30 hj hQ hLogBound28 he₁ he₂ hDFirst hDSecond
  obtain ⟨h, hParam6, good⟩ := hSaturated U hA hW hj hQ hLogBound28 he₁ he₂ hDFirst hDSecond
  obtain ⟨hT, hExponent6, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ tOfScale s := (ArithmeticCore.Scale3.le_T_of_le_million le_rfl).trans hT
  have hl : tOfScale s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans hExponent6
  have hLamOne : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (etaOfScale s) s.lam := half_le_lo (by linarith) (by linarith)
  have hTwoLe : (2 : ℝ) ≤ total_layout_size_le (tOfScale s) := by
    exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + ceilSeventhPower (tOfScale s) / 2)
  have hLoPos : (0 : ℝ) < lo (etaOfScale s) s.lam := by linarith
  have hOneLeProd : 1 ≤ (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam := by nlinarith
  have coe : (((total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam)⁻¹ : ℝ≥0) : ℝ) =
      ((total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, lowerScaleNN, Real.coe_toNNReal _ hLoPos.le]
  have hProdNe : total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, lowerScaleNN, Real.coe_toNNReal _ hLoPos.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam)⁻¹ • h,
    (hParam6.smul hA (total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hOneLeProd)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := hProjBound (𝒮 p) (Q : ℤ) (width_params_exist hW p) (hWeightBound30 p) hj (U.exists_uniform_multiplier_of_lifts p)
    have hSizeNonneg2 : total_layout_size_le (tOfScale s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at hTwoLe
      linarith
    set Z := fiberInterpInt p.1 (negatedNodeIndex (ceilSeventhPower (tOfScale s) + 2)) (fun v => exists_rounded_average v • U.x p v) Q
    set b := (𝒮 p).T.interpolated j 1 (linearCombo (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : total_layout_size_le (tOfScale s) • joinedRays (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q =
        (total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).pushforward b = (total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam)⁻¹ • (𝒮 p).pushforward
        ((total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam) • b) := by
      rw [TowerTransport.pushforward_smul, smul_smul, inv_mul_cancel₀ hProdNe, one_smul]
    have d2 : dist ((𝒮 p).pushforward Z) ((𝒮 p).pushforward ((total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam) • b)) ≤
        total_layout_size_le (tOfScale s) * (3 * lo (etaOfScale s) s.lam * (inductionError (tOfScale s) + (tOfScale s)⁻¹ ^ 8)) := by
      rw [← e0, TowerTransport.dist_pushforward]
      calc dist Z _ = dist (total_layout_size_le (tOfScale s) • (total_layout_size_le (tOfScale s))⁻¹ • Z)
            (total_layout_size_le (tOfScale s) • joinedRays (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ hSizeNonneg2, one_smul]
        _ = total_layout_size_le (tOfScale s) * dist ((total_layout_size_le (tOfScale s))⁻¹ • Z) (joinedRays (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) :=
            MetricCone.dist_smul_smul _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := normalization_error_le_half ht hl
    have hEtaEq : etaOfScale s = (tOfScale s)⁻¹ ^ 2 := rfl
    rw [← hEtaEq] at key
    rw [ArithmeticModel.reduce_smul, e1, MetricCone.dist_smul_smul, coe]
    have hShiftDistTriangle := dist_triangle (A.reduceFiltration p.1 h) ((𝒮 p).pushforward Z)
        ((𝒮 p).pushforward ((total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have hFourteen : 14 = lo (etaOfScale s) s.lam * (14 / lo (etaOfScale s) s.lam) := by field_simp
    have hLayoutSizePos : (0 : ℝ) < total_layout_size_le (tOfScale s) := by linarith
    have hsum : dist (A.reduceFiltration p.1 h) ((𝒮 p).pushforward Z) + total_layout_size_le (tOfScale s) *
        (3 * lo (etaOfScale s) s.lam * (inductionError (tOfScale s) + (tOfScale s)⁻¹ ^ 8)) ≤
        (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam * (ε₁ + ε₂ + 7 / 2 * inductionError (tOfScale s)) := by
      have hp' : dist (A.reduceFiltration p.1 h) ((𝒮 p).pushforward Z) ≤
          total_layout_size_le (tOfScale s) * (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [hFourteen] at hp'
      have : (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam * (14 / lo (etaOfScale s) s.lam + 3 * (tOfScale s)⁻¹ ^ 8) ≤
          (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam * (inductionError (tOfScale s) / 2) := by gcongr
      nlinarith
    linarith

end ArithmeticCore.E.Lifting6

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.LevelStepLifting MetricCone
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale invLogPow residueRatio)

private theorem inv_pow_six_le_induction_error {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ inductionError t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [inductionError, pow_succ, div_eq_mul_inv]
  gcongr

private theorem induction_error_le_inv_pow_five {t : ℝ} (ht : 1 ≤ t) : inductionError t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem extend_to_larger_size : doublingOfFiberApprox := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide hWeightBound30 hj hz hzJ hε₁ hε₂ hDFirst hDSecond h₁ h₂
  have ok := wide.ok
  have hExponent6 := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, hEven3⟩ := ArithmeticCore.Scale3.level_step_approximable_of_local_bounds (n := n) hA h₀ 4
      (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in ArithmeticCore.Scale3.scaleFilter, P s) → P s :=
      fun h => ArithmeticCore.Scale3.eventually_scale_iff.1 h s ok
  have hEven3 := ev hEven3
  have hApproxAtN := ev (ArithmeticCore.Scale3.eventually_split_scale_coords n (C₀ := 10) (by omega))
  have hloc := ev (ArithmeticCore.Scale3.exists_pair_approx_linear_combination n h₀ 1 (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)))
  have hApproxAuxAtN := ev (ArithmeticCore.Scale3.eventually_box_law_size_params n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (ArithmeticCore.Scale3.eventually_size_and_log_bounds n (C₀ := 10) (by omega))
  obtain ⟨-, hRatioEq24⟩ := ev ArithmeticCore.Scale3.eventually_scaled_variance_bounds
  have hti := ev (ArithmeticCore.Scale3.eventually_invLambda_le_invLogPow 8 6 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev ArithmeticCore.Scale3.eventually_invPowers_pos_antitone
  have hκ := ev (ArithmeticCore.Scale3.eventually_mul_log_pow_le_lambda 2 7 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)) (by omega))
  have hEventualScale := ev (ArithmeticCore.Scale3.eventually_mul_lambda_pow_le_J 2 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))
      (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)))
  obtain ⟨ht, hTLeLam, hLamLeJ⟩ := ev ArithmeticCore.Scale3.eventually_scale_pos
  have hSixteenLeT := ev (ArithmeticCore.Scale3.eventually_le_log 16 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.lam_pow_le_J (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))
  have hIndexJ : 16 ≤ s.J := hSixteenLeT.trans (hTLeLam.trans hLamLeJ)
  obtain ⟨hQ, -, hLogBound28⟩ := floor_exp_half_log_bounds (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.interpolated j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => levelStep_one _ j
  have zero : ∀ p, (𝒮 p).T.interpolated j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [TowerConstants2.interpolated, geodesicPoint]
  set k := ceilSeventhPower (tOfScale s) + 2 with hk
  have hShiftedEstimate := centeredCoord_nearly_uniform (J := s.J) (z := z / 2 + s.logSizeBound n 10) (by linarith) (by linarith) 0
  have sY := centeredCoord_nearly_uniform (J := s.J) (z := z - Real.log (halfExpFloor z)) (by linarith) (by linarith) 1
  obtain ⟨hSupport, hg, hSupportAux⟩ := hApproxAtN z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have hKLeLam : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ tOfScale s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ tOfScale s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, ceilSeventhPower, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (negatedNodeIndex k v) (by
    simpa [negatedNodeIndex] using (Nat.cast_le.2 v.2.le).trans hKLeLam)
  choose E' hSupportAux using hSupportAux
  choose E₁ E₂ exists_uniform_multiplier_of_lifts controlled_approx_of_same_point hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.interpolated j 1) ((𝒮 p).T.G j) _ _
    (halfExpFloor z) (E' p) (levelStep_symmetric _ hj m₁) (zero p ▸ levelStep_symmetric _ hj m₀) (levelStep_le_partitionElement _ hj m₁)
        (zero p ▸ levelStep_le_partitionElement _ hj m₀) hShiftedEstimate.isLocal sY.isLocal
    (hApproxAuxAtN z _ (by linarith) hSupport) (hSupportAux p).1 (hSupportAux p).2.1 (hSupportAux p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ hShiftedEstimate
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : ArithmeticCore.Scale3.FinitePlace2 d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ :=
      ⟨_, _, hShiftedEstimate.isLocal, sY.isLocal, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    exists_uniform_multiplier_of_lifts, fun p v => line_pair_approx_of_rename_error (by linarith) (exists_uniform_multiplier_of_lifts p) (controlled_approx_of_same_point p) (hg v)⟩
  obtain ⟨w, hParam6, hDistLe17⟩ := fibre (Q := halfExpFloor z) U hA wide hWeightBound30 hj hQ (by linarith) hε₁ hε₂ hDFirst hDSecond
  have t1 : 1 ≤ tOfScale s := by linarith
  have hFirstAtT := inv_pow_six_le_induction_error t1
  have hSecondAtT := induction_error_le_inv_pow_five t1
  have hInvPow5 : (tOfScale s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (tOfScale s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (tOfScale s)⁻¹ ^ 5 ≤ (tOfScale s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have hEightMulLeErrorRate : 8 * s.invLambdaPow 1 ≤ inductionError (tOfScale s) := hti.trans hFirstAtT
  have hLogFloorProductBound : residueRatio s * Real.log (halfExpFloor z) ≤ s.lam * s.J :=
    mul_le_mul hRatioEq24 (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have hPosOne := pos 1
  have hfin := hEven3 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * inductionError (tOfScale s)) _ _ w _ hj m₁
      (by linarith) hSupport hParam6 ?_ hDistLe17 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine ArithmeticCore.Scale3.approximable_mono hfin le_rfl ?_
    have := add_powers_le_power_sum_succ (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using hEventualScale
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : invLogPow s 5 = (tOfScale s)⁻¹ ^ 5 := rfl
    linarith

end ArithmeticCore.E.Lifting6

end

end
