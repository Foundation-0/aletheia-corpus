/- Reading edition
Shows that the average over admissible nodes of inner products of normalised scaled
families with a mean-zero vector is at most the inner product taken with the saturated
lift.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SaturatedLifts

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

theorem avg_gram_le_gram_lift {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (hCoeffBound15 : TransferCertificate.admissiblePoint ν pt) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) (z : Fin k → StructuralData w Γ) (X : SampleDomain → Γ)
    (y : w.A.M.F) (hy : y.mean2 = 0) :
    ((k : ℝ) * t)⁻¹ * ∑ v, pairing2 (LocalModels.normalizeTrunc R (t • (z v).Y X)) y ≤ pairing2 ((TransferCertificate.averagedStructuralData hν pt t R z).Y X) y := by
  classical
  set D := TransferCertificate.truncatedChartData hν t R z X with hD
  let nd : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ)
  have hNdInj2 : Function.Injective nd := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  let N : Finset (OnePoint ℚ) := Finset.univ.image nd
  let zOnImage : OnePoint ℚ → w.A.M.F := fun u => if h : ∃ v, nd v = u then D.z h.choose else 0
  have hZFactors : ∀ v, D.z v = zOnImage (nd v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [zOnImage, h, dite_true]
    rw [hNdInj2 h.choose_spec]
  have hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd := by
    intro u
    simp [N]
  have hAtMappedPointZero : ∀ v, D.ratio_scalar_descends v (LocalModels.point2 (nd v)) = 0 := by
    intro v
    simp [LocalModels.Data2.ratio_scalar_descends, D, TransferCertificate.truncatedChartData, ZeroEstimates.gradedDataOfIntegralMatrices, TransferCertificate.chartMatrix, LocalModels.point2, nd]
  let Λ := LocalModels.FrobeniusData.one2 ℚ
  have hHN := D.supportFiltration_supports_score Λ N zOnImage nd hN hAtMappedPointZero hZFactors
  have h1 := hHN.le (LocalModels.ProjectiveFiltration.constantLift Λ y) (by
    unfold LocalModels.ProjectiveFiltration.HasFiniteDegree2
    rw [LocalModels.ProjectiveFiltration.extendedDegree_constantLift]
    simp)
  rw [LocalModels.ProjectiveFiltration.filtrationScore_constantLift] at h1
  have hoff : D.IsAdapted (intPairToRat pt) := by
    refine ZeroEstimates.isAdapted_of_coprime_off_rows _ _ (Int.isCoprime_iff_gcd_eq_one.2 hCoeffBound15.1) (fun v => ?_) _ R _
    have := hCoeffBound15.2 v
    simp only [TransferCertificate.chartMatrix]
    simp
    intro h
    apply this
    linarith
  obtain ⟨s, c, hc, hs⟩ := LocalModels.exists_point_of_nested_bound hoff.1
  have h2 := LocalModels.ProjectiveFiltration.gram_le_gram_genericFiber (LocalModels.ProjectiveFiltration.constantLift Λ y) (D.supportFiltration.generatedFiltration Λ 0) s
  rw [LocalModels.ProjectiveFiltration.genericFiber_constantLift, LocalModels.SaturatedFiltration.genericFiber_generatedFiltration, LocalModels.FrobeniusData.frobenius_zero_apply] at h2
  have h3 : D.supportFiltration.eval2 (LocalModels.point2 s) = D.supportFiltration.eval2 (intPairToRat pt) := by
    rw [ZeroEstimates.fiber_eq_of_proportional D (LocalModels.pointToModel_ne_zero s) hoff (by rw [hs]; simp; ring), LocalModels.Data2.supportFiltration_eval_of_adapted D hoff]
  have hsum : ∑ u ∈ N, pairing2 (zOnImage u) y = ∑ v, pairing2 (LocalModels.normalizeTrunc R (t • (z v).Y X)) y := by
    rw [Finset.sum_image (fun a _ b _ h => hNdInj2 h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hZFactors]
    rfl
  have hyc : y.center2 = y := by
    unfold Filtration2.center2
    rw [hy, neg_zero, Filtration2.translate_zero]
  have hCenteredGramEq : pairing2 (D.supportFiltration.eval2 (intPairToRat pt)).center2 y = pairing2 (D.supportFiltration.eval2 (intPairToRat pt)) y := by
    have e := Filtration2.inner_truncation (L := w.A.M.Sub Unit) (by exact w.A.mass) (D.supportFiltration.eval2 (intPairToRat pt)) y
    rw [hyc, hy, mul_zero, sub_zero] at e
    exact e
  have key : ∑ v, pairing2 (LocalModels.normalizeTrunc R (t • (z v).Y X)) y ≤ pairing2 (D.supportFiltration.eval2 (intPairToRat pt)).center2 y := by
    rw [hCenteredGramEq, inner_comm, ← h3, ← hsum]
    exact h1.trans h2
  show ((k : ℝ) * t)⁻¹ * _ ≤ pairing2 (((k : ℝ≥0) * t)⁻¹ • (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2) y
  rw [inner_smul_left2]
  push_cast
  exact mul_le_mul_of_nonneg_left key (by positivity)

end ZetaTheory.Filter.SaturatedLifts
