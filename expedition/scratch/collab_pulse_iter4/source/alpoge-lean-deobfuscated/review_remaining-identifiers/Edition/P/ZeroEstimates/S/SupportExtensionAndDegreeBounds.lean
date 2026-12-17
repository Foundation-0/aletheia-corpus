/- Reading edition
Bounds the change in squared generic fiber norm when adjoining one support entry and
estimates the support degree using a uniform norm bound.
-/

module

public import P.Auxiliary.G.GenericFiberFrobeniusScaling
public import P.ZeroEstimates.R.RowPointsOfUnimodularMatrices

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem generic_fiber_norm_sq_increment_le (D : Data2 M k) (D' : Data2 M (k + 1)) (hg : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hz : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hR : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    {p : K × K} (hp : p ≠ 0) :
    (norm2 (D'.supportFiltration.eval2 p) ^ 2 - norm2 (D.supportFiltration.eval2 p) ^ 2) / 2 - norm2 (D'.z (Fin.last k)) ^ 2 ≤
      D.supportFiltration.truncatedLocalPairing (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
  classical
  let extendedData : Data2 M (k + 1) :=
    { D' with
      z := fun v => if v = Fin.last k then 0 else D'.z v
      int := fun v => by
        show IsIntegerStep (if v = Fin.last k then 0 else D'.z v) (D'.R v)
        by_cases h : v = Fin.last k
        · rw [if_pos h]
          exact IsIntegerStep.topPath.mono (Nat.zero_le _)
        · rw [if_neg h]
          exact D'.int v }
  have hGCastSuccSmul : ∀ v : Fin k, ∃ c : K, extendedData.g (Fin.castSuccEmb v) 0 = c • D.g v 0 := fun v =>
    ⟨1, by simp [extendedData, hg v]⟩
  have hZCastSuccTranslate : ∀ v : Fin k, extendedData.z (Fin.castSuccEmb v) = (D.z v).translate2 (((fun _ : Fin k => (0 : ℤ)) v : ℤ) : ℝ) := by
    intro v
    simp [extendedData, hz v]
  have hZOutsideRangeZero : ∀ w ∉ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)), extendedData.z w = 0 := by
    intro w hw
    have hwl : w = Fin.last k := by
      by_contra hNonzero
      exact hw ⟨w.castPred hNonzero, by simp⟩
    simp [extendedData, hwl]
  have hD0 : extendedData.supportFiltration = D.supportFiltration := by
    apply eq_of_step_eq
    funext a
    have := support_step_reindex_translate D extendedData Fin.castSuccEmb (fun _ => (0 : ℤ)) hGCastSuccSmul hZCastSuccTranslate hZOutsideRangeZero a
    simpa using this
  set nd : Fin (k + 1) → OnePoint K := fun v => rowPoint (D'.g v) with hnd
  have hinj : Function.Injective nd := rowPoint_injective D'
  set N : Finset (OnePoint K) := Finset.univ.image nd with hNEq3
  let z' : OnePoint K → M.F := fun s => if h : ∃ v, nd v = s then D'.z h.choose else 0
  let z0 : OnePoint K → M.F := fun s => if s = nd (Fin.last k) then 0 else z' s
  have hz' : ∀ v, D'.z v = z' (nd v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    show D'.z v = if h : ∃ w, nd w = nd v then D'.z h.choose else 0
    rw [dif_pos h, hinj h.choose_spec]
  have hZEqComposition : ∀ v, extendedData.z v = z0 (nd v) := by
    intro v
    show (if v = Fin.last k then 0 else D'.z v) = (if nd v = nd (Fin.last k) then 0 else z' (nd v))
    by_cases hWitness : v = Fin.last k
    · rw [if_pos hWitness, if_pos (by rw [hWitness])]
    · have hNonzero : nd v ≠ nd (Fin.last k) := fun h => hWitness (hinj h)
      rw [if_neg hWitness, if_neg hNonzero]
      exact hz' v
  have hN : ∀ s, s ∈ N ↔ s ∈ Set.range nd := by
    intro s
    simp [hNEq3]
  have hDPrimeRatioZero : ∀ v, D'.ratio_scalar_descends v (point2 (nd v)) = 0 := fun v => linearForm_rowPoint_eq_zero (D'.g v)
  have hExtendedRatioZero : ∀ v, extendedData.ratio_scalar_descends v (point2 (nd v)) = 0 := hDPrimeRatioZero
  have H0 := Data2.supportFiltration_supports_score extendedData (FrobeniusData.one2 K) N z0 nd hN hExtendedRatioZero hZEqComposition
  have H' := Data2.supportFiltration_supports_score D' (FrobeniusData.one2 K) N z' nd hN hDPrimeRatioZero hz'
  have hSecondCondition := (H0.norm_sq_variation_bounds H').2
  rw [hD0] at hSecondCondition
  have hLastMemN : nd (Fin.last k) ∈ N := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hx : z' (nd (Fin.last k)) = D'.z (Fin.last k) := (hz' _).symm
  have hLastZero : z0 (nd (Fin.last k)) = 0 := if_pos rfl
  have hoff : ∀ s, s ≠ nd (Fin.last k) → z0 s = z' s := fun s hs => if_neg hs
  have hdist : ∑ s ∈ N, dist (z0 s) (z' s) = norm2 (D'.z (Fin.last k)) := by
    rw [Finset.sum_eq_single_of_mem (nd (Fin.last k)) hLastMemN]
    · rw [hLastZero, hx]
      have := dist_self_box (0 : M.F) (D'.z (Fin.last k))
      rwa [zero_box] at this
    · intro s _ hs
      rw [hoff s hs, dist_self]
  have hScoreDiffEq : ProjectiveFiltration.filtrationScore N z' (D.supportFiltration.generatedFiltration (FrobeniusData.one2 K) 0) - ProjectiveFiltration.filtrationScore N z0 (D.supportFiltration.generatedFiltration (FrobeniusData.one2 K) 0) =
      ProjectiveFiltration.localPairing (nd (Fin.last k)) (D'.z (Fin.last k)) (D.supportFiltration.generatedFiltration (FrobeniusData.one2 K) 0) := by
    unfold ProjectiveFiltration.filtrationScore
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem (nd (Fin.last k)) hLastMemN]
    · rw [hLastZero, hx, ProjectiveFiltration.local_pairing_zero_left, sub_zero]
    · intro s _ hs
      rw [hoff s hs, sub_self]
  have hcon : ProjectiveFiltration.localPairing (nd (Fin.last k)) (D'.z (Fin.last k)) (D.supportFiltration.generatedFiltration (FrobeniusData.one2 K) 0) =
      D.supportFiltration.truncatedLocalPairing (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
    have hOneFixesLast : (FrobeniusData.one2 K).onePointInverseIterate 0 (nd (Fin.last k)) = nd (Fin.last k) := frobenius_zero_apply _ _
    rw [SaturatedFiltration.localPairing_generatedFiltration, hOneFixesLast]
    simp only [FrobeniusData.one_qpow, one_smul, NNReal.coe_one, div_one]
    show D.supportFiltration.localPairing (chartMatrix (rowPoint (D'.g (Fin.last k)))) (D'.z (Fin.last k)) = _
    rw [localPairing_chart_eq D.supportFiltration (D'.det _), SaturatedFiltration.localPairing_eq_truncated (D'.det _) D.supportFiltration (D'.int _)]
  have hn1 : norm2 (D'.supportFiltration.generatedFiltration (FrobeniusData.one2 K) 0) ^ 2 = norm2 (D'.supportFiltration.eval2 p) ^ 2 := by
    rw [← inner_self, SaturatedFiltration.gram_generatedFiltration, SaturatedFiltration.generic_self_eq_fiber_norm_sq _ hp]
  have hn2 : norm2 (D.supportFiltration.generatedFiltration (FrobeniusData.one2 K) 0) ^ 2 = norm2 (D.supportFiltration.eval2 p) ^ 2 := by
    rw [← inner_self, SaturatedFiltration.gram_generatedFiltration, SaturatedFiltration.generic_self_eq_fiber_norm_sq _ hp]
  rw [hScoreDiffEq, hdist, hcon, hn1, hn2] at hSecondCondition
  linarith

theorem support_degree_le_norm_sq_sub_fiber (D : Data2 M k) {ζ : ℝ} (hζ : ∀ v, norm2 (D.z v) ≤ ζ) {p : K × K} (hp : p ≠ 0) :
    D.supportFiltration.degree4 ≤ ((k : ℝ) ^ 2 * ζ ^ 2 - norm2 (D.supportFiltration.eval2 p) ^ 2) / 2 := by
  have hScoreProperty := D.filtrationScore_supportFiltration
  unfold Data2.filtrationScore at hScoreProperty
  rw [D.supportFiltration.generic_self_eq_fiber_norm_sq hp] at hScoreProperty
  have hLocalTermBound : ∀ v, D.supportFiltration.truncatedLocalPairing (D.g v) (D.z v) (D.R v) ≤ ζ * norm2 (D.supportFiltration.eval2 p) := by
    intro v
    have h1 := (truncated_local_pairing_bounds (D.det v) D.supportFiltration (D.z v) (D.R v) (D.int v)).2
    have hp' : ((-(D.g v) 0 1, (D.g v) 0 0) : K × K) ≠ 0 := by
      intro h
      apply D.det v
      have hGZeroOneEqZero : (D.g v) 0 1 = 0 := by simpa using congrArg Prod.fst h
      have hGZeroZeroEqZero : (D.g v) 0 0 = 0 := by simpa using congrArg Prod.snd h
      rw [Matrix.det_fin_two, hGZeroOneEqZero, hGZeroZeroEqZero]
      ring
    have e1 := D.supportFiltration.generic_self_eq_fiber_norm_sq hp
    have e2 := D.supportFiltration.generic_self_eq_fiber_norm_sq hp'
    have h2 : norm2 (D.supportFiltration.eval2 (-(D.g v) 0 1, (D.g v) 0 0)) ≤ norm2 (D.supportFiltration.eval2 p) := by
      nlinarith [normOf_nonneg (D.supportFiltration.eval2 (-(D.g v) 0 1, (D.g v) 0 0)), normOf_nonneg (D.supportFiltration.eval2 p)]
    calc D.supportFiltration.truncatedLocalPairing (D.g v) (D.z v) (D.R v) ≤ pairing2 (D.z v) (D.supportFiltration.eval2 (-(D.g v) 0 1, (D.g v) 0 0)) := h1
      _ ≤ |pairing2 (D.z v) (D.supportFiltration.eval2 (-(D.g v) 0 1, (D.g v) 0 0))| := le_abs_self _
      _ ≤ norm2 (D.z v) * norm2 (D.supportFiltration.eval2 (-(D.g v) 0 1, (D.g v) 0 0)) := abs_inner_le_norm_mul_norm _ _
      _ ≤ ζ * norm2 (D.supportFiltration.eval2 p) :=
        mul_le_mul (hζ v) h2 (normOf_nonneg _) ((normOf_nonneg _).trans (hζ v))
  have hsum : ∑ v, D.supportFiltration.truncatedLocalPairing (D.g v) (D.z v) (D.R v) ≤ k * (ζ * norm2 (D.supportFiltration.eval2 p)) := by
    calc ∑ v, D.supportFiltration.truncatedLocalPairing (D.g v) (D.z v) (D.R v) ≤ ∑ _v : Fin k, ζ * norm2 (D.supportFiltration.eval2 p) :=
          Finset.sum_le_sum fun v _ => hLocalTermBound v
      _ = k * (ζ * norm2 (D.supportFiltration.eval2 p)) := by simp
  nlinarith [sq_nonneg ((k : ℝ) * ζ - norm2 (D.supportFiltration.eval2 p))]

end ZeroEstimates
