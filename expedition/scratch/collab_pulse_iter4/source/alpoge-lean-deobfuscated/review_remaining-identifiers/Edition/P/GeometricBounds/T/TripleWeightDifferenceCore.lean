/- Reading edition
Shows the integer-indexed combination weight built from energy and a base weight is a
difference of bounded log weights and scales linearly, then assembles the core estimate.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma bounded_weight_nat_smul2 (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {B : X → ℝ}
    (hB : U.IsLogSumOfSquares B) (k : ℕ) : U.IsLogSumOfSquares ((k : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, hz, -, hAddClosed2, -⟩ := hM n X U hU
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact hAddClosed2 _ _ ih hB

private lemma weight_difference_add2 (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ ψ : X → ℝ}
    (hφ : U.IsDifferenceOfLogWeights φ) (hψ : U.IsDifferenceOfLogWeights ψ) : U.IsDifferenceOfLogWeights (φ + ψ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  obtain ⟨-, -, -, -, -, -, -, hAddClosed2, -⟩ := hM n X U hU
  exact ⟨B + C, B' + C', hAddClosed2 _ _ hB hC, hAddClosed2 _ _ hB' hC', by abel⟩

private lemma weight_difference_nat_smul (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsDifferenceOfLogWeights φ) (k : ℕ) : U.IsDifferenceOfLogWeights ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact ⟨(k : ℝ) • B, (k : ℝ) • B', bounded_weight_nat_smul2 hM hU hB k, bounded_weight_nat_smul2 hM hU hB' k,
    smul_sub _ _ _⟩

private lemma weight_difference_int_smul (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsDifferenceOfLogWeights φ) (k : ℤ) : U.IsDifferenceOfLogWeights ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ⟨(j : ℝ) • B, (j : ℝ) • B', bounded_weight_nat_smul2 hM hU hB j, bounded_weight_nat_smul2 hM hU hB' j,
      by push_cast; rw [smul_sub]⟩
  · exact ⟨(j : ℝ) • B', (j : ℝ) • B, bounded_weight_nat_smul2 hM hU hB' j, bounded_weight_nat_smul2 hM hU hB j,
      by push_cast; rw [neg_smul, smul_sub, neg_sub]⟩

private lemma mem_weight_span_of_weight_difference3 {U : BranchedDomain X n} {φ : X → ℝ} (hφ : U.IsDifferenceOfLogWeights φ) : U.IsAdmissibleFunction φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma tripleWeight_isDifference (hM : RegularFunctionFacts) {d : ℕ} {U : BranchedDomain X n} (hU : U.IsFiniteCover) {y : X → ComplexVec d}
    {κ : X → ℝ} (hψ : U.IsLogSumOfSquares (energy y)) (hκ : U.IsDifferenceOfLogWeights κ) (v : ℤ × ℤ × ℤ) : U.IsDifferenceOfLogWeights (U.integerWeightCombination y κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.IsDifferenceOfLogWeights U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  have hψ' : U.IsDifferenceOfLogWeights (energy y) := ⟨energy y, 0, hψ, hz, (sub_zero _).symm⟩
  exact weight_difference_add2 hM hU (weight_difference_add2 hM hU (weight_difference_int_smul hM hU hα' _)
    (weight_difference_int_smul hM hU hψ' _)) (weight_difference_int_smul hM hU hκ _)

end Weights

private lemma tripleWeight_nsmul {X : Type} {n d : ℕ} (U : BranchedDomain X n) (y : X → ComplexVec d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) (m : ℕ) :
    U.integerWeightCombination y κ ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) = (m : ℝ) • U.integerWeightCombination y κ v := by
  simp only [BranchedDomain.integerWeightCombination, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]


private lemma iterate_fwd_diff_int_cast_div (f : ℕ → ℤ) (c : ℝ) (n m : ℕ) :
    (fwdDiff 1)^[n] (fun k => (f k : ℝ) / c) m = (((fwdDiff 1)^[n] f m : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma dim_le_of_subset {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem core_implication : CoreImplication := by
  intro l hLeftIndependent common lawExists hSlopeLower hSlopeUpper hChordSlopeBounds lowerBound hAuxExists deep hGenusBoundedByDegree n d M X _ U V y κ v
    hD hVSub2 η hη
  obtain ⟨hUSpec, hopen, hDegreeInput, ⟨b, hind⟩, hcan⟩ := hD
  obtain ⟨⟨J, hUV⟩, h, hh, hhSpec⟩ := hVSub2
  have hUs : U.IsFiniteCover := hUSpec.1
  obtain ⟨-, -, -, -, -, hNormLe, hCoordNondeg, -, hRegularAux⟩ := l.hData27 (n + 1) X U hUs
  obtain ⟨hψ, -⟩ := hAuxExists (n + 1) d X U y hUs hDegreeInput
  have hκ : U.IsDifferenceOfLogWeights κ := by
    obtain ⟨c, hc⟩ := hcan.free
    exact ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, hc, bounded_weight_nat_smul2 l.hData27 hUs hCoordNondeg c,
      (add_sub_cancel_right _ _).symm⟩
  have hUSpecialMem : U.IsDifferenceOfLogWeights (U.integerWeightCombination y κ v) := tripleWeight_isDifference l.hData27 hUs hψ hκ v
  obtain ⟨hVAdmissible, hChangeMono, hNonvanish, hChangeSpec⟩ := l.change (n + 1) X U V J hUSpec hUV
  have hVs : V.IsFiniteCover := hVAdmissible.1
  obtain ⟨-, -, -, -, -, -, hVCoordNondeg, -, hVRegularAux⟩ := l.hData27 (n + 1) X V hVs
  obtain ⟨T, I, -, hCommonAux, hWeightEq, -⟩ := common (n + 1) X U V V J J hUSpec hUV hUV
  obtain ⟨-, -, hNonvanishV, hChangeV⟩ := l.change (n + 1) X V T I hVAdmissible hWeightEq
  set g := V.genericLineDegree (logSeparationSum y)
  obtain ⟨X', _, π, e, m', he, hm', hcov, hlift, hroots, hCoverAux⟩ :=
    deep n d ⌈2 * |g| / η⌉₊ X (Fin (M + 1)) U y b (fun i => κ + ((i : ℕ) : ℝ) • U.integerWeightCombination y κ v) hUSpec hopen hDegreeInput
      hind (fun i => weight_difference_add2 l.hData27 hUs hκ (weight_difference_nat_smul l.hData27 hUs hUSpecialMem i)) η hη
  obtain ⟨hChange, -, -, -, hChangeConclusion⟩ := hChangeSpec X' π e hcov
  obtain ⟨hCoverT, -, -, -, hChangeTConclusion⟩ := hChangeV X' π e hChange
  obtain ⟨hWs, hPullSpec, -⟩ := l.cover (n + 1) X X' V π e hVs hChange
  have hePosReal : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨fun m => (((dim ((V.pull π).bergmanSpaceWithPotential ((m : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨hPairingNeZero, -, -, -, -, hLine⟩ := l.line n
    obtain ⟨-, -, -, -, -, hNormLe2, -, -, -⟩ := l.hData27 (n + 1) X' (V.pull π) hWs
    have hIndependentBound := hLeftIndependent.pointConsequence n X' (V.pull π) 0 hWs hNormLe2
    have hGenusBound := hGenusBoundedByDegree n d m' e X X' U V J y κ π hUSpec hDegreeInput hκ hcan.finite hUV hcov (by omega) hroots
    obtain ⟨L, hLIndependent, hL2, hLGenusBound⟩ := (hIndependentBound.and ((hLine X' (V.pull π) hWs).and hGenusBound)).exists
    obtain ⟨hCs, hJoinedSpec, -⟩ := hL2
    obtain ⟨-, -, -, -, -, hJoinedNormLe, -, -, -⟩ := l.hData27 1 X' ((V.pull π).joinedRays L) hCs
    have hJoinedZero : ((V.pull π).joinedRays L).degree3 0 = 0 := by
      have := ((l.degree X' _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    have hRatioLe12 : 2 * g / m' ≤ η := by
      have hDegreePosReal : (0 : ℝ) < m' := by exact_mod_cast (show 0 < m' by omega)
      have h1 : 2 * |g| / η < m' := (Nat.le_ceil _).trans_lt (by exact_mod_cast hm')
      rw [div_lt_iff₀ hη] at h1
      rw [div_le_iff₀ hDegreePosReal]
      nlinarith [le_abs_self g]
    intro m hm
    have hLower23 := hLIndependent m hm
    simp only [zero_add] at hLower23
    have hJoinedBound := hLeftIndependent.riemannRochStep X' ((V.pull π).joinedRays L) 0 m hCs hJoinedNormLe hm
    simp only [zero_add] at hJoinedBound
    rw [iterate_fwd_diff_int_cast_div (fun k => (dim ((V.pull π).bergmanSpaceWithPotential ((k : ℝ) • (V.pull π).α)) : ℤ)), hLower23,
      Int.cast_natCast, hJoinedBound, hJoinedZero, hJoinedSpec, hPullSpec, le_div_iff₀ hePosReal]
    have hGenusCastBound := hLGenusBound
    push_cast at hGenusCastBound ⊢
    nlinarith [mul_le_mul_of_nonneg_left hRatioLe12 hePosReal.le]
  · intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set t : ℝ := -(2 * n + 4) / m with ht
    have hAlphaInV : V.IsLogSumOfSquares U.α := hChangeMono _ hCoordNondeg
    have hφ : V.IsAdmissibleFunction (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span hVCoordNondeg) (Submodule.smul_mem _ t (Submodule.subset_span hAlphaInV))
    have hChordBound := (hChordSlopeBounds n X V hVAdmissible).2.2 U.α hAlphaInV t
    have hhom := (hSlopeLower n X V _ hVAdmissible hφ).2.1 m hm0
    have hSlopeUpperBound := (hSlopeUpper n X V T I _ hVAdmissible hWeightEq (Submodule.smul_mem _ (m : ℝ) hφ)).1
    have hAlphaTEqU : T.α = U.α := by
      funext x
      simp only [BranchedDomain.α, hCommonAux]
    have hAlphaBound : V.IsAdmissibleFunction ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span hVCoordNondeg)
    have hCoverLowerBound := lowerBound n e X X' T π ((m : ℝ) • V.α) (hWeightEq.1) hCoverT (hNonvanishV _ hAlphaBound)
    have hcont : ContinuousOn (((m : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((hVRegularAux _ hAlphaBound).1.comp hChange.1.continuousOn fun _ hx => hx)
    rw [(hChangeTConclusion _ hcont).2.2.1] at hCoverLowerBound
    have hsplit : (m : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (m : ℝ) • (V.α + t • U.α) := by
      rw [hAlphaTEqU, smul_add, smul_smul, ht, mul_div_cancel₀ _ hm0.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, hSlopeUpperBound, hhom] at hCoverLowerBound
    have key : (m : ℝ) ^ (n + 1) * (V.indexWeight + t * ((n + 1) * V.genericLineDegree U.α)) =
        (m : ℝ) ^ (n + 1) * V.indexWeight - (2 * n + 4) * m ^ n * ((n + 1) * V.genericLineDegree U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have hMPowNonneg : (0 : ℝ) ≤ (m : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ hePosReal, ← key]
    have := mul_le_mul_of_nonneg_left hChordBound hMPowNonneg
    have hdim : (((V.pull π).bergmanSpaceWithPotential (((m : ℝ) • V.α) ∘ π))) = (V.pull π).bergmanSpaceWithPotential ((m : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at hCoverLowerBound
    nlinarith
  · intro m hmM
    beta_reduce
    have hb := hCoverAux ⟨m, by omega⟩
    simp only at hb
    have hSpecialNonvanishing : U.IsAdmissibleFunction (U.integerWeightCombination y κ v) := mem_weight_span_of_weight_difference3 hUSpecialMem
    have hAlphaBound : V.IsAdmissibleFunction ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span hVCoordNondeg)
    have hβ : V.IsAdmissibleFunction (U.integerWeightCombination y κ v - V.α) :=
      Submodule.sub_mem _ (hNonvanish _ hSpecialNonvanishing) (Submodule.subset_span hVCoordNondeg)
    have hmul := (lawExists (n + 1) X X' V π e ((m : ℝ) • V.α) (U.integerWeightCombination y κ v - V.α) h m hVAdmissible hChange hAlphaBound hβ hh
      hhSpec).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((m : ℝ) • U.integerWeightCombination y κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((hRegularAux _ (Submodule.smul_mem _ _ hSpecialNonvanishing)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(hChangeConclusion _ hcont).2.2.1] at hmul
    have hsub := hcan.bounded ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) X' π e hcov hlift
    rw [tripleWeight_nsmul] at hsub
    obtain ⟨hPullUAdmissible, -, -, -, -, hPullUAux, -⟩ := l.cover (n + 1) X X' U π e hUs hcov
    have hSumNonvanishing : U.IsAdmissibleFunction (κ + (m : ℝ) • U.integerWeightCombination y κ v) :=
      Submodule.add_mem _ (mem_weight_span_of_weight_difference3 hκ) (Submodule.smul_mem _ _ hSpecialNonvanishing)
    have := ((l.chartAux (n + 1) X' (U.pull π) hPullUAdmissible).2 _ (hPullUAux _ hSumNonvanishing)).2.1
    have hle : dim ((V.pull π).bergmanSpaceWithPotential ((m : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).boundedStepPoints ((κ + (m : ℝ) • U.integerWeightCombination y κ v) ∘ π)) :=
      hmul.trans (dim_le_of_subset hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).bergmanSpaceWithPotential ((m : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.volume3 (κ + (m : ℝ) • U.integerWeightCombination y κ v - (1 / 2 : ℝ) • energy y) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ hePosReal]
    linarith

end ArithmeticCore.MilnorWood2.Normalization2
