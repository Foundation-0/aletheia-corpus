/- Reading edition
Builds rescaled support data from a Frobenius-type structure, shows the generated
filtrations scale by the factor Q f, and bounds generated scores by Gram pairings to
obtain a squared-norm lower bound.
-/

module
public import P.Auxiliary.F.FiniteDegreeFiltrationScores

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace ShiftDiscretize
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : Data2 M k) (Λ : FrobeniusData K)
variable {nd : Fin k → OnePoint K}

theorem exists_smul_chartRow_of_vanishing {v : Fin k} {s : OnePoint K} (h : D.ratio_scalar_descends v (point2 s) = 0) : ∃ c : K, D.g v 0 = c • chartMatrix s 0 :=
  by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun i => ?_⟩
    simp [Data2.ratio_scalar_descends, point2] at h
    fin_cases i <;> simp [chartMatrix, h]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun i => ?_⟩
    simp [Data2.ratio_scalar_descends, point2] at h
    fin_cases i <;> simp [chartMatrix]
    linear_combination h

theorem nodes_injective_of_vanishing (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0) : Function.Injective nd := by
  intro v w hvw
  by_contra hNonzero
  obtain ⟨c, hc⟩ := exists_smul_chartRow_of_vanishing D (hg v)
  obtain ⟨c', hc'⟩ := exists_smul_chartRow_of_vanishing D (hg w)
  apply D.pairwise_first_rows_independent hNonzero
  rw [hc, hc', hvw]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem chartMatrix_up_one_row_zero (s : OnePoint K) (a : Fin 2) : chartMatrix (Λ.up 1 s) 0 a = Λ.φ (chartMatrix s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [FrobeniusData.up, chartMatrix]

def scaledSupportData (inj : Function.Injective nd) (f : ℕ) : Data2 M k :=
  chartData ((frobeniusRoot_injective Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0)

include hg in
theorem genericFiber_scaledSupportData (f : ℕ) (s : OnePoint K) :
    (scaledSupportData D Λ inj f).supportFiltration.eval2 (point2 (Λ.onePointInverseIterate f s)) = Λ.Q f • D.supportFiltration.eval2 (point2 s) := by
  induction f generalizing s with
  | zero =>
    have e := support_genericFiber_reindex_translate (scaledSupportData D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [scaledSupportData, chartData] using exists_smul_chartRow_of_vanishing D (hg v))
      (fun v => by simp [scaledSupportData, chartData, Q_zero]) (fun w hw => (hw ⟨w, rfl⟩).elim) (point2 s) 1 one_ne_zero
    simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, Filtration2.translate_zero] at e
    simp [e, Q_zero]
  | succ f ih =>
    rw [eval_frobeniusLift Λ (scaledSupportData D Λ inj f) (scaledSupportData D Λ inj (f + 1))
      (fun v a => by simp [scaledSupportData, chartData, ← chartMatrix_up_one_row_zero, FrobeniusData.up_one_down_succ])
      (fun v => by simp [scaledSupportData, chartData, Q_succ, mul_smul]) _ (pointToModel_ne_zero _),
      ← FrobeniusData.pointToModel_up_one, FrobeniusData.up_one_down_succ, ih, Q_succ, mul_smul]

include hg in
theorem generated_scaledSupportFiltration (f : ℕ) : (scaledSupportData D Λ inj f).supportFiltration.generatedFiltration Λ f = Λ.Q f • D.supportFiltration.generatedFiltration Λ 0 :=
  ProjectiveFiltration.ext_genericFiber _ _ fun s => by
  rw [SaturatedFiltration.genericFiber_generatedFiltration, genericFiber_scaledSupportData D Λ inj hg, ProjectiveFiltration.eval_smul_of_ne_zero, SaturatedFiltration.genericFiber_generatedFiltration, FrobeniusData.frobenius_zero_apply]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : PointEnumeration N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem stageScore_eq_scaledScore_div (f : ℕ) (c : SaturatedFiltration M) : generatedScoreLowerBound Λ N z f c = (scaledSupportData D Λ hN.inj f).filtrationScore c / Λ.Q f := by
  rw [generatedScoreLowerBound, Data2.filtrationScore, hN.sum_eq_sum_enum, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [SaturatedFiltration.localPairing_generatedFiltration, ← hz]
  congr 1
  exact SaturatedFiltration.localPairing_eq_truncated ((scaledSupportData D Λ hN.inj f).det v) c ((scaledSupportData D Λ hN.inj f).int v)

include hg

theorem stageScore_le_support_gram (f : ℕ) (c : SaturatedFiltration M) : generatedScoreLowerBound Λ N z f c ≤ pairing2 (c.generatedFiltration Λ f) (D.supportFiltration.generatedFiltration Λ 0) := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.qpow_pos f
  rw [stageScore_eq_scaledScore_div D Λ hN hz, div_le_iff₀ hQ]
  calc _ ≤ c.genericInner (scaledSupportData D Λ hN.inj f).supportFiltration := Data2.filtrationScore_le_genericInner _ c
    _ = _ := by
      rw [← SaturatedFiltration.gram_generatedFiltration c _ f (Λ := Λ), generated_scaledSupportFiltration D Λ hN.inj hg, inner_smul_right2, mul_comm]

theorem filtrationScore_le_support_gram {ξ : ProjectiveFiltration Λ M} (h : ξ.HasFiniteDegree2) : ProjectiveFiltration.filtrationScore N z ξ ≤ pairing2 ξ (D.supportFiltration.generatedFiltration Λ 0) := by
  obtain ⟨f, c, low, hc, hLow, hle⟩ := exists_generated_score_approx N z h
  have hcont : Continuous fun x : ProjectiveFiltration Λ M => pairing2 x (D.supportFiltration.generatedFiltration Λ 0) :=
    continuous_inner2.comp (continuous_id.prodMk continuous_const)
  exact le_of_tendsto_of_tendsto' hLow ((hcont.tendsto ξ).comp hc)
    fun n => (hle n).trans (stageScore_le_support_gram D Λ hg hN hz _ _)

theorem support_norm_sq_le_filtrationScore : norm2 (D.supportFiltration.generatedFiltration Λ 0) ^ 2 ≤ ProjectiveFiltration.filtrationScore N z (D.supportFiltration.generatedFiltration Λ 0) := by
  have h0 := generated_scaledSupportFiltration D Λ hN.inj hg 0
  rw [Q_zero, one_smul] at h0
  have e := generatedScoreLowerBound_le_score N z 0 (scaledSupportData D Λ hN.inj 0).supportFiltration (Λ := Λ)
  rw [stageScore_eq_scaledScore_div D Λ hN hz, Q_zero, NNReal.coe_one, div_one, Data2.filtrationScore_supportFiltration,
    ← SaturatedFiltration.gram_generatedFiltration _ _ 0 (Λ := Λ), h0, inner_self] at e
  exact e

end ShiftDiscretize
end LocalModels
end AuxiliaryTheory
