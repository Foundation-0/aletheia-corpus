/- Reading edition
States that the global volume inequality follows from jet indices, point bounds, matched
generation, threshold characterizations, an extension hypothesis and a branch estimate,
via a model integral power bound.
-/

import P.SurfaceInequalities.P.ParameterSetWeightsAndVolume
import P.SurfaceInequalities.G.GlobalVolumeInequalityProofPart2

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem auxiliary_bound_of_branch_estimates (hJetIndex : WeightedMinorProperties) (hPointBounds2 : PointBounds2) (hMatchedGen2 : MatchedGenerated) (hLocalEstimate13 : DeltaThresholdCharacterization) (hSpreadThreshold : SpreadThresholdCharacterization) (hProductFormula3 : ProductFormulaAxioms)
    (hBranchEstimate : EvaluationSupFormula) : GlobalVolumeInequality := by
  intro E _ _ _ T S K _ _ _ D N J f f₁ Z V y l hD hLocalData hf hV hFibreInterp hfE hEntrySupport hP hFs
  obtain ⟨hna, hHeightAdd, hHeightAux, -, hHoloLog⟩ := hProductFormula3 E T
  have hm : 2 ≤ S.m := hD.low.2.2.2
  have hmem : ∀ i, f i ∈ D.X.R S.m 0 := fun i => hf.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hfMem : ∀ i, D.f i ∈ D.X.R S.m 0 := fun i => hD.basis.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hf1Mem : ∀ i, f₁ i ∈ D.X.R 1 0 := fun i => hV.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hDf1Mem : ∀ i, D.f₁ i ∈ D.X.R 1 0 := fun i => hD.basis.2.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hw : 0 < S.m := by omega
  have hMatchedRes := (hMatchedGen2 Qbar K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.vanishing_weights.2.1 hD.progressionPlaces.2.1 hmem hf).2
    S.σ' D.f hD.basis.1 hD.unit.1
  have hN₁ := (hMatchedGen2 Qbar K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.vanishing_weights.2.2 hD.progressionPlaces.2.2 hf1Mem
    hV.1).2 S.σ₁ D.f₁ hD.basis.2 hD.unit.2
  have hPf := hPointBounds2 Qbar K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ D.f hw hD.vanishing_weights.2.1 hD.progressionPlaces.2.1 hfMem
  have hPointRes := hPointBounds2 Qbar K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ D.f₁ one_pos hD.vanishing_weights.2.2 hD.progressionPlaces.2.2 hDf1Mem
  have hGf := hBranchEstimate Qbar K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.vanishing_weights.2.1 hD.progressionPlaces.2.1 hmem
  have hBranchRes := hBranchEstimate Qbar K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.vanishing_weights.2.2 hD.progressionPlaces.2.2 hf1Mem
  have hvol : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin,
      D.toAuxiliaryCoordinates.determinantNorm v + l v ≤ -Real.log (v ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det) := by
    intro v hWitness
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q' j).val D.X.x) S.m j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (hPf.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (hJetIndex Qbar (Fin S.M') _ (evaluationMatrix3 D.Q' D.f)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < weightedMaxMinor v (evaluationMatrix3 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      hR.2.2.2.2 (hPf.1 hD.basis.1.1) hwt
    have hDetPos9 : 0 < v ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det := v.pos hMatchedRes.1
    have e : weightedMaxMinor v (evaluationMatrix3 D.Q' f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) =
        weightedMaxMinor v ((evaluationMatrix3 D.Q' f).submatrix id S.σ' * evaluationMatrix3 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      congrArg (fun A => weightedMaxMinor v A (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) hMatchedRes.2.1
    have hg : evaluationDetSup v D.X D.b S.L' S.m f ≤ Real.exp (-l v) := by
      unfold evaluationDetSup
      refine Real.iSup_le (fun Q => ?_) (Real.exp_pos _).le
      have h1 := hP.determinantNorm v hWitness Q.1 (fun j => (Q.2 j).1)
      calc weightedEvaluationDet v D.X D.b S.m f Q.1 = Real.exp (-l v) * (Real.exp (l v) * weightedEvaluationDet v D.X D.b S.m f Q.1) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-l v) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-l v) := mul_one _
    have hM : v ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det *
        weightedMaxMinor v (evaluationMatrix3 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) ≤ Real.exp (-l v) := by
      rw [← hR.1, ← e, ← hGf v]; exact hg
    have hl := Real.log_le_log (mul_pos hDetPos9 hpos) hM
    rw [Real.log_mul hDetPos9.ne' hpos.ne', Real.log_exp] at hl
    have ev : D.toAuxiliaryCoordinates.determinantNorm v = Real.log (weightedMaxMinor v (evaluationMatrix3 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) := rfl
    linarith
  have hLogEq : ∀ v : AbsoluteValue Qbar ℝ, Real.log (evaluationDetSup v D.X D.b S.L₁ 1 f₁) =
      Real.log (v ((evaluationMatrix3 D.Q₁ f₁).submatrix id S.σ₁).det) + D.toAuxiliaryCoordinates.baseVolume v := by
    intro v
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1 j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (hPointRes.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (hJetIndex Qbar (Fin S.M₁) _ (evaluationMatrix3 D.Q₁ D.f₁)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < weightedMaxMinor v (evaluationMatrix3 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      hR.2.2.2.2 (hPointRes.1 hD.basis.2.1) hwt
    have hDetPos9 : 0 < v ((evaluationMatrix3 D.Q₁ f₁).submatrix id S.σ₁).det := v.pos hN₁.1
    have e : weightedMaxMinor v (evaluationMatrix3 D.Q₁ f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) =
        weightedMaxMinor v ((evaluationMatrix3 D.Q₁ f₁).submatrix id S.σ₁ * evaluationMatrix3 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      congrArg (fun A => weightedMaxMinor v A (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) hN₁.2.1
    have ev : D.toAuxiliaryCoordinates.baseVolume v = Real.log (weightedMaxMinor v (evaluationMatrix3 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) := rfl
    rw [hBranchRes v, e, hR.1, Real.log_mul hDetPos9.ne' hpos.ne', ev]
  have hg2 : (0 : ℝ) ≤ 2 * S.g - 2 := by
    have h := hD.low.1
    have : (2 : ℝ) ≤ S.g := by exact_mod_cast h
    linarith
  have hDiscLeY : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.toAuxiliaryCoordinates.minWeight2 J v ≤ y v := by
    rintro v (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact (min_le_left _ _).trans (hP.inf w)
    · rcases hP.fin w with h | ⟨hN!, ν, κ, θ, hθ, hc, ht, hy⟩
      · exact (min_le_left _ _).trans h
      · have hL := factorial_abs_eq_one_of_le (hna w) hLocalData hN!
        obtain ⟨-, -, -, h4⟩ := hLocalEstimate13 S Qbar K D hD (T.fin w) (hna w) hL ν κ.ν
        obtain ⟨hδ, hThetaBound⟩ := h4 θ hθ hc
        obtain ⟨t1, t2⟩ := hSpreadThreshold S Qbar K D hD (T.fin w) ν κ.ν κ.m
        refine (min_le_right _ _).trans ((ciInf_le (Finite.bddBelow_range _) (ν, κ)).trans ?_)
        have e : D.toAuxiliaryCoordinates.candidateWeight J (T.fin w) (ν, κ) = (2 * S.g - 2) * (max ((D.branchCoordinates ν).logMaxPairingNorm (T.fin w) κ.ν)
          (logSupDividedDifferenceDet (T.fin w) D.b D.u 1 - κ.α * localContribution2 (T.fin w) (D.q ν)) + logSupDividedDifferenceDet (T.fin w) D.b D.u S.r -
            logSupDividedDifferenceDet (T.fin w) D.b D.u 1) + 3 * κ.z * localContribution2 (T.fin w) (D.q ν) + S.A * ((D.branchCoordinates ν).delta (T.fin w)
              (wt (T.fin w) D.b D.toAuxiliaryCoordinates.ξ) + (D.branchCoordinates ν).squareThickening (T.fin w) κ.ν κ.m) := rfl
        rw [e, hδ, le_antisymm ((t2 0 le_rfl).mpr ht) t1]
        linarith [mul_le_mul_of_nonneg_left
          (max_le_max_right (logSupDividedDifferenceDet (T.fin w) D.b D.u 1 - κ.α * localContribution2 (T.fin w) (D.q ν)) hThetaBound) hg2]
  have hBinomNonneg : (0 : ℝ) ≤ S.m * (S.m - 1) / 2 := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ S.m * (S.m - 1) := by nlinarith
    linarith
  have hDetProp : IsInBaseField E ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det := supportedOn_det _ fun i j => hfE i (S.σ' j)
  have hd₁ : IsInBaseField E ((evaluationMatrix3 D.Q₁ f₁).submatrix id S.σ₁).det := supportedOn_det _ fun i j => hEntrySupport i (S.σ₁ j)
  have hLogRes := hHoloLog _ hDetProp
  have hl₁ := hHoloLog _ hd₁
  have hVRes := hV.2 E T hFibreInterp
  have hA1 : HasFinitePlaceSupport T (fun v => -1 * Real.log (v ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det)) ∧
      T.total_layout_size_le (fun v => -1 * Real.log (v ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det)) =
        -1 * T.total_layout_size_le (fun v => Real.log (v ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det)) := hHeightAux _ (-1) hLogRes.1
  have hHeightDet := hHeightAdd (fun v => Real.log (v ((evaluationMatrix3 D.Q₁ f₁).submatrix id S.σ₁).det))
    (fun v => -1 * Real.log (v ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det)) hl₁.1 hA1.1
  have hHeightLog := hHeightAdd (fun v => -Real.log (evaluationDetSup v D.X D.b S.L₁ 1 f₁))
    (fun v => Real.log (v ((evaluationMatrix3 D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det)) hVRes.1 hHeightDet.1
  have hY : HasFinitePlaceSupport T (fun v => S.m * (S.m - 1) / 2 * y v) ∧
      T.total_layout_size_le (fun v => S.m * (S.m - 1) / 2 * y v) = S.m * (S.m - 1) / 2 * T.total_layout_size_le y := hHeightAux y _ hP.fs.1
  have hHeightSum := hHeightAdd (fun v => S.m * (S.m - 1) / 2 * y v)
    (fun v => -Real.log (evaluationDetSup v D.X D.b S.L₁ 1 f₁) + (Real.log (v ((evaluationMatrix3 D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det))) hY.1 hHeightLog.1
  have hG := hHeightAdd (fun v => D.toAuxiliaryCoordinates.volumeDeficit2 J v) l hFs hP.fs.2
  have hBoundSum : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.toAuxiliaryCoordinates.volumeDeficit2 J v + l v ≤
      S.m * (S.m - 1) / 2 * y v + (-Real.log (evaluationDetSup v D.X D.b S.L₁ 1 f₁) +
        (Real.log (v ((evaluationMatrix3 D.Q₁ f₁).submatrix id S.σ₁).det) +
          -1 * Real.log (v ((evaluationMatrix3 D.Q' f).submatrix id S.σ').det))) := by
    intro v hWitness
    have eg : D.toAuxiliaryCoordinates.volumeDeficit2 J v = S.m * (S.m - 1) / 2 * D.toAuxiliaryCoordinates.minWeight2 J v + D.toAuxiliaryCoordinates.determinantNorm v - D.toAuxiliaryCoordinates.baseVolume v := rfl
    have h1 := hvol v hWitness
    have h2 := hLogEq v
    have h3 := mul_le_mul_of_nonneg_left (hDiscLeY v hWitness) hBinomNonneg
    linarith
  have hcmp := (hHeightAdd _ _ hG.1 hHeightSum.1).2.2 0 (fun v => by rw [add_zero]; exact hBoundSum _ (.inl ⟨v, rfl⟩))
    (fun v => hBoundSum _ (.inr ⟨v, rfl⟩))
  linarith [hG.2.1, hHeightSum.2.1, hHeightLog.2.1, hHeightDet.2.1, hY.2, hA1.2, hLogRes.2, hl₁.2, hVRes.2]

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9
