/- Reading edition
Derive the plateau profile conversion from existence of band approximants, the main approximation
statement and the filter statement. Combine the two segment constructions at common thresholds.
-/

module

public import P.Zeta.U.UniformBandApproximationConstruction
public import P.Zeta.S.ScaleParameterMonotonicity
public import P.Zeta.S.SegmentDominanceAndRoundingBounds
public import P.Zeta.A.AsymptoticBlockStackApproximation
public import P.Zeta.P.ProfileConstructionInputStatements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IndexSize

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

theorem segment_outputs_assembly (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) (hF : ZetaTheory.Filter.FilterStatement) :
    ProfileFamilyConstruction.PlateauProfileConversion := by
  obtain ⟨cA, C₁, hA⟩ := exists_asymptotic_block_stack_approx hH hT hF
  obtain ⟨cB, C₃', hCThreePrime, hB⟩ := uniform_band_approximation_construction hH
  refine ⟨max cA cB, max C₁ (C₃' + 1), ?_⟩
  intro ce hce β₀ cp hβ₀ hBetaBound hcp
  obtain ⟨hReducedBetaLower, hBeta, hBeEstimate⟩ := shrinkBeta_bounds hβ₀ hBetaBound
  have hBetaPos : 0 < reducedBeta β₀ := by linarith
  obtain ⟨C, hCPos, hA1⟩ := hA ce (le_of_max_le_left hce) (reducedBeta β₀) cp hBetaPos hBeEstimate hcp
  have hCpSqDivFourPos : 0 < cp ^ 2 / 4 := by positivity
  obtain ⟨cKey, hCKey, hB1⟩ := hB ce (le_of_max_le_right hce) β₀ (cp ^ 2 / 4) C hβ₀ hBetaBound hCpSqDivFourPos (by linarith)
  obtain ⟨cm, hCmPos, hCm⟩ := exists_density_lower_bound
  refine ⟨cm * β₀ ^ 4 * (cp ^ 2 / 4), cp ^ 2 / 4, cKey, by positivity, hCpSqDivFourPos, ?_⟩
  intro ϑ C' A'' cg hTheta
  obtain ⟨A₁, h₁, hA₁, hh₁, hBandParameters⟩ := hB1 ϑ C' A'' cg hTheta
  obtain ⟨A', h₀', hThresholdPos, hA2⟩ := hA1 ϑ A₁ hTheta hA₁
  refine ⟨max A' A₁, max h₀' h₁, lt_max_of_lt_left hThresholdPos, ?_⟩
  intro a
  obtain ⟨offsetA, combinedOffset, hAuxBound⟩ := hA2 a
  obtain ⟨offsetB, scaleExponentB, hBandThreshold⟩ := hBandParameters (a + 2 + |offsetA|)
  refine ⟨offsetB, max combinedOffset scaleExponentB, ?_⟩
  intro B
  obtain ⟨xA, hxA2⟩ := hAuxBound B
  obtain ⟨xB, -, hxB2⟩ := hBandThreshold B
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (SegmentParameterBounds.eventually_segment_size_bounds (xA := xA) (xB := xB) (C := C)
    (cp := cp) (cr := cp ^ 2 / 4) hTheta (lt_max_of_lt_left hThresholdPos : 0 < max h₀' h₁) (by linarith : (0 : ℝ) < A₁)
    (by linarith : (0 : ℝ) ≤ C) hβ₀)
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m Λ _ _ _ f e₀ G G' hGRel hmn hcard hCount hMapHyp hfm he₀ hG'
  obtain ⟨hxA, hxB, hx2, hLogLt, hnLower2, hxMid, hnLarge, hEtaLe, hsum⟩ := hx₀ x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hEtaPos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have hEtaLeH0 : η ≤ x ^ (-h₀') := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have hEtaLeH1 : η ≤ x ^ (-h₁) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have hPowLeEta : x ^ (-(a + 2 + |offsetA|)) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg offsetA])).trans hη₁
  have hEtaBeta : η ≤ β₀ ^ 2 / 10 ^ 6 := hη₂.trans hEtaLe
  have hb2 : β₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hβ₀.le hBetaBound 2
  have hEtaSmall : η ≤ 1 / 100 := by norm_num at hb2; linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) (hnLower2.trans hn₁)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hnpos
    · exact h
  have hOneLeN : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hCLeN : C ≤ n := hnLarge.trans hn₁
  obtain ⟨hs1, hsSecond, hsThird, hsFourth⟩ := SegmentParameterBounds.ceil_log_cube_ratio_bounds (n := (n : ℝ)) (l := Real.log x) hOneLeN (by linarith)
  refine ⟨⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊, hs1, hsSecond, ?_⟩
  obtain ⟨hr1, hrBound3⟩ := SegmentParameterBounds.floor_half_scaled_m_bounds hcp hn1 hGRel hmn (hnLower2.trans hn₁)
  have hFloorLe : ⌊cp * m / 2⌋₊ ≤ n := by exact_mod_cast hrBound3
  have hLogOne : 1 ≤ Real.log x := by linarith
  have hE0Le : e₀ ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
    have h1 : (e₀ : ℝ) ≤ n * Real.log x ^ 2 :=
      le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) he₀
    have h2 : Real.log x ^ 2 ≤ Real.log x ^ 3 := pow_le_pow_right₀ hLogOne (by norm_num)
    have h3 : (e₀ : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
      linarith [mul_le_mul_of_nonneg_left h2 hnpos.le, hsThird]
    exact_mod_cast h3
  obtain ⟨N₁, eq, eq₁, hN₁, hEqSpec, hEqs, heqs, hseq, hSeqBound2, hFinal⟩ :=
    hxA2 x hxA η hη₁ hEtaLeH0 n hn₁ hn₂ m hGRel hmn Λ f e₀ _ hcard hCount hMapHyp hfm hsThird hsFourth hE0Le
  haveI : Nonempty (Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₁) := by
    obtain ⟨ℓ⟩ := (inferInstance : Nonempty Λ)
    exact ⟨(⟨(ℓ, Fin.last m), by simp⟩, ⟨0, hN₁⟩)⟩
  have hΦ := SegmentParameterBounds.card_tail_index_prod_fin_le (r := ⌊cp * m / 2⌋₊) hx2 hcard hEqSpec hmn hn1 hn₂
  have hLogCube : Real.log x ≤ Real.log x ^ 3 := by
    simpa using pow_le_pow_right₀ hLogOne (show 1 ≤ 3 by norm_num)
  have hEqLower : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq := by
    linarith [mul_le_mul_of_nonneg_left hLogCube hnpos.le, mul_le_mul_of_nonneg_right hLogLt hnpos.le, hseq, hsThird]
  have hEqLeCeil : (eq : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by exact_mod_cast heqs
  have hEqUpper : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 := hEqLeCeil.trans hsFourth
  obtain ⟨baseIndex, M', hM2, hM', hNM, h2h, hMPrime, hW⟩ :=
    hxB2 x hxB η hPowLeEta hEtaLeH1 n hn₁ hn₂ ⌊cp * m / 2⌋₊ (Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₁)
      (replicatedBlockWeight (m := m) (r := ⌊cp * m / 2⌋₊) (N₁ := N₁) f) eq eq₁ G' hr1 hFloorLe hΦ hG' hEqLower hEqUpper hEqs hSeqBound2
  have hFloorLower : 10 ^ 6 / β₀ ≤ (⌊cp * m / 2⌋₊ : ℝ) := by
    have := (div_le_iff₀ hCpSqDivFourPos).1 (hxMid.trans hn₁)
    linarith
  refine ⟨⌊cp * m / 2⌋₊, segmentCount (reducedBeta β₀) ⌊cp * m / 2⌋₊ baseIndex, M', segmentOutput η (reducedBeta β₀) ⌊cp * m / 2⌋₊ baseIndex,
    lowerShellIndex η (reducedBeta β₀), hM2, hr1, hFloorLe, ?_, hM', hNM, fun t k => gridCount_le _ _ _ _ t k,
    unitIntervalModel_gridCount hEtaPos hBetaPos.le hBeEstimate, startIndex_nonneg hEtaPos hBeEstimate, abs_startIndex_mul_le_one hEtaPos hEtaSmall hBetaPos.le hBeEstimate,
    fun t k hk => count_support_window hEtaPos hBetaPos.le hBeta hBeEstimate t k hk, ?_, hMPrime, ?_⟩
  · unfold segmentCount
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  · calc cm * β₀ ^ 4 * (cp ^ 2 / 4) * n = cm * β₀ ^ 4 * (cp ^ 2 / 4 * n) := by ring
      _ ≤ cm * β₀ ^ 4 * ⌊cp * m / 2⌋₊ := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ ≤ _ := hCm hβ₀ hBetaBound hEtaPos hEtaBeta hFloorLower h2h
  intro w sc h E ρ o ε lo U δ hS hSB2
  have hSA : ProfileFamilyConstruction.ProfileScaleHypotheses ce combinedOffset B x sc h := scaleParameters_mono hx1 (le_max_left _ _) hS
  have hSB : ProfileFamilyConstruction.ProfileScaleHypotheses ce scaleExponentB B x sc h := scaleParameters_mono hx1 (le_max_right _ _) hS
  obtain ⟨witness, hWitness⟩ := hW w sc h hSB hSB2
  refine ⟨witness, ?_⟩
  intro wArg hArg hρ hlo hU hε ho hδ hL
  subst hlo
  have hTNonneg : (0 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hRootTNonneg : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTNonneg _
  have hL' := SegmentParameterBounds.stageDominates_mono (o' := sc.T ^ (-(7 / 10 : ℝ))) (ε' := (n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (U' := sc.T ^ (1 / 1000 : ℝ) / 4) (δ' := x ^ (-max A' A₁)) ho hε hU hδ hL
  have hPowLe : (n : ℝ) ^ (-max C₁ (C₃' + 1)) ≤ (n : ℝ) ^ (-C₁) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeN (neg_le_neg (le_max_left _ _))
  have hPowLeA : x ^ (-max A' A₁) ≤ x ^ (-A') :=
    Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _))
  obtain ⟨S, ζ, hζ, hControlledApprox⟩ := hFinal w sc h E ρ (sc.T ^ (-(7 / 10 : ℝ))) ((n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (sc.T ^ (1 / 1000 : ℝ) / 4) (x ^ (-max A' A₁)) hSA hSB2 wArg hArg hρ le_rfl (by linarith)
    (Real.rpow_nonneg hTNonneg _) le_rfl (Real.rpow_nonneg hnpos.le _) hPowLe (Real.rpow_nonneg hx0.le _) hPowLeA hL'
  have hSumLe : C * x ^ (-max A' A₁) + x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) := by
    have h1 : x ^ (-max A' A₁) ≤ x ^ (-A₁) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C), hsum]
  have hNegThirdLeNegQuarter : x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hSumLeN : C * (n : ℝ) ^ (-max C₁ (C₃' + 1)) + x ^ (-(A₁ / 3)) ≤ (n : ℝ) ^ (-C₃') + x ^ (-(A₁ / 3)) := by
    have := SegmentParameterBounds.mul_neg_rpow_le_of_exponent_gap2 hOneLeN hCLeN (le_max_right C₁ (C₃' + 1)) (by linarith)
    linarith
  revert S
  rw [show (3 * (sc.n : ℝ) * Real.log sc.Y) = 3 * (n : ℝ) * Real.log sc.Y by rw [hSB2]]
  intro S hControlledApprox
  exact hWitness E _ _ _ _ (sc.T ^ (1 / 1000 : ℝ) / 4 / 2) _ _ _ S ζ wArg hArg le_rfl le_rfl le_rfl le_rfl
    (by linarith) (by linarith) hSumLe hNegThirdLeNegQuarter hζ hSumLeN hControlledApprox

end ZetaTheory.SieveParams.IndexSize
