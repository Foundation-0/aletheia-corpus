/- Reading edition
Studies the support filtration of data with generic fibers, computing step values, first
moments and dimension sums, and bounding family scores by Gram pairings, with explicit
formulas for small numbers of points.
-/

module
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.S.SaturatedFiltrationLocalPairing
import P.Auxiliary.S.SaturatedFiltrationIntegrals
import P.Auxiliary.G.GeneratedFamilyFromData
import P.Auxiliary.D.DimensionBoundsViaLinearProducts
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem map_product_le_sections {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.toFiltration3 (D.z v)) (e : ℕ) : d.inducedMap _ (D.sectionSubmodule e) ≤ D'.sectionSubmodule e := by
  classical
  unfold Data2.sectionSubmodule
  refine le_iInf fun v => ((d.inducedMap _).mono (iInf_le _ v)).trans ?_
  have hu := (det_symPowMatrix_ne_zero (D.det v) e).isUnit
  rw [d.split_map_of_invertible (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu), hg, hR, hz v]
  refine SubmoduleModel.Sub.map_mono2 _ ?_
  unfold productSub
  exact le_iInf fun j => ((d.inducedMap _).mono (iInf_le _ j)).trans (d.le_comap _ _)
namespace Data2
variable (D : Data2 M k)
theorem supportFiltration_eval_step (p : K × K) (a : ℝ) : (D.supportFiltration.eval2 p).step a = (D.generatedFamily (D.stepIndex a)).eval2 p :=
  (D.supportFiltration.eval_steps_form_filtration p).toFiltration_step a
theorem supportFiltration_eval_of_adapted {p : K × K} (hp : D.IsAdapted p) : D.supportFiltration.eval2 p = D.eval2 p :=
  Filtration2.ext (funext fun a => by rw [supportFiltration_eval_step, D.eval_step_eq_map hp, D.eval_generatedFamily_off_support _ hp])
set_option linter.unusedVariables false in
theorem supportFiltration_eval_boundedBy {p : K × K} (hp : p ≠ 0) : IsIntegerStep (D.supportFiltration.eval2 p) D.degree2 := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [supportFiltration_eval_step, supportFiltration_eval_step, stepIndex, stepIndex, Int.ceil_intCast]
  · rw [supportFiltration_eval_step, DataLemmas.generatedFamily_eq_top_of_large D (by simp [stepIndex, Int.ceil_neg]; omega),
      SaturatedFamily.eval_const2]
  · rw [supportFiltration_eval_step, show D.stepIndex (D.degree2 + 1) = 0 by simp [stepIndex], DataLemmas.generatedFamily_zero,
      SaturatedFamily.eval_const2]
private theorem supportFiltration_eval_step_radius_sub (p : K × K) (j : ℕ) :
    (D.supportFiltration.eval2 p).step (D.degree2 - j) = (D.generatedFamily (j + 1)).eval2 p := by
  rw [supportFiltration_eval_step, DataLemmas.stepIndex_totalRadius_sub]
theorem dim_product_eq_sum_steps {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteRankModel.size2 (D.sectionSubmodule e) = ∑ j ∈ Finset.range e, FiniteRankModel.size2 ((D.supportFiltration.eval2 p).step (D.degree2 - j)) := by
  simp only [supportFiltration_eval_step_radius_sub, SaturatedFamily.dim_eval_eq_growthRate _ hp, growthRate_generatedFamily, rho2, Nat.add_one_sub_one]
  rw [Finset.sum_range_sub (fun j => FiniteRankModel.size2 (D.sectionSubmodule j)), LinearProducts.dim_fin_zero, sub_zero]
theorem supportFiltration_degree_eq_sum {p : K × K} (hp : p ≠ 0) : (D.supportFiltration.eval2 p).mean2 = ∑ v, (D.z v).mean2 := by
  have h := (D.supportFiltration_eval_boundedBy hp).state_comparison_of_same_subset
  have h' := D.dim_sections_shift 0
  rw [zero_add] at h'
  simp only [Nat.cast_zero, zero_mul, zero_add] at h'
  rw [← D.dim_product_eq_sum_steps hp, h', Finset.sum_add_distrib, ← Finset.sum_mul] at h
  simp only [degree2, Nat.cast_sum] at h
  linarith
theorem sum_dim_product_eq_norm_sq {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.degree2), FiniteRankModel.size2 (D.sectionSubmodule (e + 1)) =
    (norm2 (D.supportFiltration.eval2 p) ^ 2 + (2 * D.degree2 + 1) * ∑ v, (D.z v).mean2 + D.degree2 * (D.degree2 + 1) * M.mass2) / 2 := by
  have hI := D.supportFiltration_eval_boundedBy hp
  have h1 :=
    DataLemmas.sum_prefix_eq_weighted_sum (fun j => FiniteRankModel.size2 ((D.supportFiltration.eval2 p).step (D.degree2 - j))) (2 * D.degree2)
  simp only [← D.dim_product_eq_sum_steps hp] at h1
  rw [h1, hI.norm_sq_eq_weighted_step_sum, ← D.supportFiltration_degree_eq_sum hp]
  have h2 := hI.state_comparison_of_same_subset
  have h3 : ∑ j ∈ Finset.range (2 * D.degree2),
        ((2 * D.degree2 : ℕ) - j : ℝ) * FiniteRankModel.size2 ((D.supportFiltration.eval2 p).step (D.degree2 - j)) =
      (∑ j ∈ Finset.range (2 * D.degree2),
          (2 * ((D.degree2 : ℝ) - j) - 1) * FiniteRankModel.size2 ((D.supportFiltration.eval2 p).step (D.degree2 - j)) +
        (2 * D.degree2 + 1) *
          ∑ j ∈ Finset.range (2 * D.degree2), FiniteRankModel.size2 ((D.supportFiltration.eval2 p).step (D.degree2 - j))) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h3, ← h2]
  ring
set_option linter.unusedSectionVars false in
theorem tendsto_familyScore {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : Tendsto
    (fun e : ℕ => FiniteRankModel.size2 (M := M) (𝔟.b e ⊓ D.sectionSubmodule e) - (e - D.degree2) * 𝔟.growthRate) atTop (𝓝 (D.familyScore 𝔟)) := by
  have hq : ∑ v, 2 * D.R v = 2 * D.degree2 := by rw [degree2, Finset.mul_sum]
  have hj := 𝔟.tendsto_dim_distinct_jet_constraints D.g D.det D.pairwise_first_rows_independent (fun v => 2 * D.R v) fun v => jetStepSpace (D.z v) (D.R v)
  beta_reduce at hj
  rw [hq] at hj
  simp only [← sections_eq_iInf_jet_comap] at hj
  rw [← Filter.tendsto_add_atTop_iff_nat (2 * D.degree2)]
  convert (hj.sub h.tendsto_pairing).sub_const (D.degree2 * 𝔟.growthRate) using 1
  · funext e
    push_cast
    ring
  · simp only [familyScore, SaturatedFamily.truncatedLocalPairing, Finset.sum_sub_distrib, ← Finset.sum_mul, degree2, Nat.cast_sum]
    ring_nf
theorem familyScore_le_inner {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {p : K × K} (hp : p ≠ 0) :
    D.familyScore 𝔟 ≤ pairing2 (Filtration2.indicator2 (𝔟.eval2 p)) (D.supportFiltration.eval2 p) := by
  refine le_of_tendsto (D.tendsto_familyScore h) (eventually_atTop.2 ⟨2 * D.degree2, fun e he => ?_⟩)
  have h1 := DataLemmas.gram_indicator_add_eq_dim_sum (D.supportFiltration_eval_boundedBy hp) (𝔟.eval2 p) he
  have h2 := DataLemmas.dim_inf_le_sum_genericFiber D 𝔟 hp e
  simp only [supportFiltration_eval_step_radius_sub, SaturatedFamily.dim_eval_eq_growthRate _ hp] at h1
  linarith
private theorem inner_generatedFamily_eq (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    pairing2 (Filtration2.indicator2 ((D.generatedFamily e).eval2 p)) (D.supportFiltration.eval2 p) = FiniteRankModel.size2 (D.sectionSubmodule e) - (e - D.degree2) * D.rho2 e := by
  have h1 :=
    DataLemmas.gram_indicator_add_eq_dim_sum (D.supportFiltration_eval_boundedBy hp) ((D.generatedFamily e).eval2 p) (n := e + 2 * D.degree2) (by omega)
  rw [Finset.sum_range_add] at h1
  have h2 : ∀ i ∈ Finset.range e,
      FiniteRankModel.size2 (M := M) ((D.generatedFamily e).eval2 p ⊓ (D.supportFiltration.eval2 p).step (D.degree2 - i)) =
        FiniteRankModel.size2 (M := M) ((D.supportFiltration.eval2 p).step (D.degree2 - i)) := fun i hi => by
    rw [supportFiltration_eval_step_radius_sub,
      inf_eq_right.2 (SaturatedFamily.eval_mono (DataLemmas.generatedFamily_mono D (by simp at hi; omega)) p)]
  have h3 : ∀ i ∈ Finset.range (2 * D.degree2),
      FiniteRankModel.size2 (M := M) ((D.generatedFamily e).eval2 p ⊓ (D.supportFiltration.eval2 p).step (D.degree2 - (e + i : ℕ))) =
        D.rho2 e := fun i _ => by
    rw [supportFiltration_eval_step_radius_sub, inf_eq_left.2 (SaturatedFamily.eval_mono (DataLemmas.generatedFamily_mono D (by omega)) p),
      SaturatedFamily.dim_eval_eq_growthRate _ hp, growthRate_generatedFamily]
  rw [Finset.sum_congr rfl h2, ← D.dim_product_eq_sum_steps hp, Finset.sum_congr rfl h3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, SaturatedFamily.dim_eval_eq_growthRate _ hp, growthRate_generatedFamily] at h1
  push_cast at h1
  linarith
theorem familyScore_generatedFamily_eq_inner (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.familyScore (D.generatedFamily e) = pairing2 (Filtration2.indicator2 ((D.generatedFamily e).eval2 p)) (D.supportFiltration.eval2 p) := by
  refine le_antisymm (D.familyScore_le_inner (D.generatedFamily_hasFiniteDegree e) hp) ?_
  rw [D.inner_generatedFamily_eq e hp]
  refine ge_of_tendsto (D.tendsto_familyScore (D.generatedFamily_hasFiniteDegree e)) (eventually_atTop.2 ⟨e, fun n hn => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : D.shiftSpan e (e + j) ≤ (D.generatedFamily e).b (e + j) ⊓ D.sectionSubmodule (e + j) :=
    le_inf (D.shiftSpan_le_saturatedFamily (by omega)) (D.shiftSpan_le_sections (by omega))
  have h2 := FiniteRankModel.dim_mono h1
  rw [D.dim_shiftSpan] at h2
  rw [growthRate_generatedFamily]
  push_cast
  linarith
theorem familyScore_add_le_join_inf {𝔟 otherFamily4 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) :
    D.familyScore 𝔟 + D.familyScore otherFamily4 ≤ D.familyScore (𝔟.join2 otherFamily4) + D.familyScore (𝔟.inf2 otherFamily4) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_familyScore h).add (D.tendsto_familyScore h'))
    ((D.tendsto_familyScore (h.join2 h')).add (D.tendsto_familyScore (h.inf2 h'))) fun e => ?_
  have hm := FiniteRankModel.dim_sup_add_dim_inf (𝔟.b e ⊓ D.sectionSubmodule e) (otherFamily4.b e ⊓ D.sectionSubmodule e)
  have h1 : 𝔟.b e ⊓ D.sectionSubmodule e ⊔ otherFamily4.b e ⊓ D.sectionSubmodule e ≤ (𝔟.join2 otherFamily4).b e ⊓ D.sectionSubmodule e :=
    sup_le (inf_le_inf_right _ (SaturatedFamily.le_iff_pointwise.1 SaturatedFamily.le_join_left2 e))
      (inf_le_inf_right _ (SaturatedFamily.le_iff_pointwise.1 SaturatedFamily.le_join_right e))
  have h2 : 𝔟.b e ⊓ D.sectionSubmodule e ⊓ (otherFamily4.b e ⊓ D.sectionSubmodule e) = (𝔟.inf2 otherFamily4).b e ⊓ D.sectionSubmodule e := by
    show _ = 𝔟.b e ⊓ otherFamily4.b e ⊓ D.sectionSubmodule e
    exact (inf_inf_distrib_right _ _ _).symm
  have hr : ((e : ℝ) - D.degree2) * (𝔟.join2 otherFamily4).growthRate + ((e : ℝ) - D.degree2) * (𝔟.inf2 otherFamily4).growthRate =
      ((e : ℝ) - D.degree2) * 𝔟.growthRate + ((e : ℝ) - D.degree2) * otherFamily4.growthRate := by
    rw [← mul_add, ← mul_add, SaturatedFamily.growthRate_join_add_inf h h']
  rw [h2] at hm
  linarith [FiniteRankModel.dim_mono h1]
theorem familyScore_le_pushforward {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (D' : Data2 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.toFiltration3 (D.z v)) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : D.familyScore 𝔟 ≤ D'.familyScore (𝔟.pushforward2 d) := by
  obtain ⟨hf, hrk, -, -⟩ := 𝔟.pushforward_degree_and_eval_limit d h
  have hTotalRadiusEq : D'.degree2 = D.degree2 := by simp [degree2, hR]
  refine le_of_tendsto_of_tendsto' (D.tendsto_familyScore h) (D'.tendsto_familyScore hf) fun e => ?_
  rw [hrk, hTotalRadiusEq]
  have hs : d.inducedMap (Fin e) (𝔟.b e) ≤ (𝔟.pushforward2 d).b e :=
    LinearProducts.le_saturation (fun e => d.inducedMap (Fin e) (𝔟.b e)) e
  have h1 : d.inducedMap _ (𝔟.b e ⊓ D.sectionSubmodule e) ≤ (𝔟.pushforward2 d).b e ⊓ D'.sectionSubmodule e :=
    ((d.inducedMap _).mono.map_inf_le _ _).trans (inf_le_inf hs (map_product_le_sections d D D' hg hR hz e))
  linarith [FiniteRankModel.dim_mono h1, d.rank_split_eq _ (𝔟.b e ⊓ D.sectionSubmodule e)]
omit [Infinite K] in
private theorem filtrationScore_eq_integral (c : SaturatedFiltration M) :
    Integrable (fun a => D.familyScore (c.step a) - if a < 0 then ∑ v, (D.z v).mean2 else 0) ∧
      D.filtrationScore c = ∫ a, (D.familyScore (c.step a) - if a < 0 then ∑ v, (D.z v).mean2 else 0) := by
  have hi : ∀ v, Integrable fun a =>
      (c.step a).truncatedLocalPairing (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).mean2 else 0 := fun v =>
    DataLemmas.integrable_step c (fun 𝔟 : SaturatedFamily M => 𝔟.truncatedLocalPairing (D.g v) (D.z v) (D.R v))
      ((DataLemmas.truncated_local_pairing_const (D.det v) (D.int v) ⊥).trans
        (by rw [Filtration2.indicator_bot, gram_zero_left4]))
      ((DataLemmas.truncated_local_pairing_const (D.det v) (D.int v) ⊤).trans (Filtration2.inner_indicator_top _))
  have hd : Integrable fun a => (c.step a).degree4 := by
    simpa using
      DataLemmas.integrable_step c SaturatedFamily.degree4 (SaturatedFamily.const_finiteDegree_and_degree_zero ⊥).2 (SaturatedFamily.const_finiteDegree_and_degree_zero ⊤).2
  have he : ∀ a, D.familyScore (c.step a) - (if a < 0 then ∑ v, (D.z v).mean2 else 0) =
      ∑ v, ((c.step a).truncatedLocalPairing (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).mean2 else 0) -
        (c.step a).degree4 := by
    intro a
    split_ifs <;> simp [familyScore, Finset.sum_sub_distrib, sub_right_comm]
  simp only [he]
  refine ⟨(integrable_finsetSum _ fun v _ => hi v).sub hd, ?_⟩
  rw [integral_sub (integrable_finsetSum _ fun v _ => hi v) hd,
    integral_finsetSum _ fun v _ => hi v]
  rfl
private theorem filtrationScore_le_inner_eval (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) :
    D.filtrationScore c ≤ pairing2 (c.eval2 p) (D.supportFiltration.eval2 p) := by
  obtain ⟨hi, he⟩ := D.filtrationScore_eq_integral c
  obtain ⟨hi', hInnerIntegralEq⟩ := DataLemmas.inner_eq_integral_centered_step (c.eval2 p) (D.supportFiltration.eval2 p)
  rw [D.supportFiltration_degree_eq_sum hp] at hi' hInnerIntegralEq
  rw [he, hInnerIntegralEq]
  refine integral_mono hi hi' fun a => ?_
  simp only [SaturatedFiltration.eval2, IsFiltration.toFiltration_step]
  exact sub_le_sub_right (D.familyScore_le_inner (c.deg a) hp) _
theorem filtrationScore_le_genericInner (c : SaturatedFiltration M) : D.filtrationScore c ≤ c.genericInner D.supportFiltration :=
  ge_of_tendsto' (SaturatedFiltration.tendsto_fiber_gram_generic_inner c D.supportFiltration) fun s => D.filtrationScore_le_inner_eval c (pointToModel_ne_zero s)
theorem filtrationScore_supportFiltration : D.filtrationScore D.supportFiltration = D.supportFiltration.genericInner D.supportFiltration := by
  have hp : ((1 : K), (0 : K)) ≠ 0 := by simp
  refine le_antisymm (D.filtrationScore_le_genericInner _) (le_of_eq ?_)
  rw [SaturatedFiltration.generic_self_eq_fiber_norm_sq _ hp, ← inner_self, (D.filtrationScore_eq_integral _).2,
    (DataLemmas.inner_eq_integral_centered_step _ _).2, D.supportFiltration_degree_eq_sum hp]
  congr 1
  funext a
  rw [supportFiltration_eval_step, ← D.familyScore_generatedFamily_eq_inner _ hp]
  rfl
end Data2
theorem genericDist_supportFiltration_le (D D' : Data2 M k) (hg : D.g = D'.g) : D.supportFiltration.genericDist D'.supportFiltration ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have hD : ∀ c : SaturatedFiltration M, D.filtrationScore c = ∑ v, c.localPairing (D.g v) (D.z v) - c.degree4 := fun c => by
    rw [Data2.filtrationScore, Finset.sum_congr rfl fun v _ => (SaturatedFiltration.localPairing_eq_truncated (D.det v) c (D.int v)).symm]
  have hD' : ∀ c : SaturatedFiltration M, D'.filtrationScore c = ∑ v, c.localPairing (D.g v) (D'.z v) - c.degree4 := fun c => by
    rw [Data2.filtrationScore,
      Finset.sum_congr rfl fun v _ => (SaturatedFiltration.localPairing_eq_truncated (D'.det v) c (D'.int v)).symm, hg]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    SaturatedFiltration.local_pairing_mixed_diff_le (D.det v) D.supportFiltration D'.supportFiltration (D.z v) (D'.z v)
  rw [← Finset.sum_mul] at hs
  simp only [Finset.sum_sub_distrib] at hs
  have a1 := hD D'.supportFiltration ▸ D.filtrationScore_le_genericInner D'.supportFiltration
  have a2 := hD' D.supportFiltration ▸ D'.filtrationScore_le_genericInner D.supportFiltration
  have a3 := hD D.supportFiltration ▸ D.filtrationScore_supportFiltration
  have hFiltrationSpec := hD' D'.supportFiltration ▸ D'.filtrationScore_supportFiltration
  have hc := DataLemmas.generic_inner_comm D.supportFiltration D'.supportFiltration
  unfold SaturatedFiltration.genericDist at hs ⊢
  exact DataLemmas.sqrt_le_of_mul_bound (Finset.sum_nonneg fun v _ => dist_nonneg) (by linarith)
theorem dist_supportFiltration_eval_le (D D' : Data2 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.supportFiltration.eval2 p) (D'.supportFiltration.eval2 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine le_trans ?_ (genericDist_supportFiltration_le D D' hg)
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_norm_sq_sub_inner, ← SaturatedFiltration.generic_self_eq_fiber_norm_sq _ hp, ← SaturatedFiltration.generic_self_eq_fiber_norm_sq _ hp]
  linarith [SaturatedFiltration.generic_inner_le_fiber_gram D.supportFiltration D'.supportFiltration hp]
theorem scaled_adjoint_product_nonneg (D : Data2 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, pairing2 (D.z v) y ≤ pairing2 (D.supportFiltration.eval2 p) y := by
  have hS : ∀ S : M.Sub Unit,
      ∑ v, pairing2 (Filtration2.indicator2 S) (D.z v) ≤ pairing2 (Filtration2.indicator2 S) (D.supportFiltration.eval2 p) := fun S => by
    have := D.familyScore_le_inner (SaturatedFamily.const_finiteDegree_and_degree_zero S).1 hp
    rwa [Data2.familyScore, (SaturatedFamily.const_finiteDegree_and_degree_zero S).2, sub_zero, SaturatedFamily.eval_const2,
      Finset.sum_congr rfl fun v _ => DataLemmas.truncated_local_pairing_const (D.det v) (D.int v) S] at this
  have hInnerIntegralAt := fun v => DataLemmas.inner_eq_integral_centered_step y (D.z v)
  obtain ⟨hi, he⟩ := DataLemmas.inner_eq_integral_centered_step y (D.supportFiltration.eval2 p)
  rw [inner_comm, he, Finset.sum_congr rfl fun v _ => (inner_comm _ _).trans (hInnerIntegralAt v).2,
    ← integral_finsetSum _ fun v _ => (hInnerIntegralAt v).1]
  refine integral_mono (integrable_finsetSum _ fun v _ => (hInnerIntegralAt v).1) hi fun a => ?_
  have := hS (y.step a)
  simp only [Finset.sum_sub_distrib, D.supportFiltration_degree_eq_sum hp]
  split_ifs <;> simp <;> linarith
theorem supportFiltration_eval_two (D : Data2 M 2) (p : K × K) (hp : p ≠ 0) : D.supportFiltration.eval2 p = D.z 0 ⊞₂ D.z 1 := by
  refine (Filtration2.box_eq_of_step_and_firstMoment_le (fun a b => ?_) ?_).symm
  · have h := DataLemmas.iInf_step_le_supportFiltration D ![a, b] p
    rw [Fin.sum_univ_two] at h
    refine le_trans (le_iInf fun v => ?_) h
    fin_cases v
    exacts [inf_le_left, inf_le_right]
  · rw [D.supportFiltration_degree_eq_sum hp, Fin.sum_univ_two]
theorem supportFiltration_eval_one (D : Data2 M 1) (p : K × K) (hp : p ≠ 0) : D.supportFiltration.eval2 p = D.z 0 := by
  refine (Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) ?_).symm
  · simpa using DataLemmas.iInf_step_le_supportFiltration D (fun _ => a) p
  · rw [D.supportFiltration_degree_eq_sum hp, Fin.sum_univ_one]
theorem supportFiltration_eval_zero (D : Data2 M 0) (p : K × K) (hp : p ≠ 0) : D.supportFiltration.eval2 p = 0 := by
  have hI := D.supportFiltration_eval_boundedBy hp
  rw [show D.degree2 = 0 by simp [Data2.degree2]] at hI
  refine (Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) ?_).symm
  · rw [Filtration2.zero_step]
    split_ifs with ha
    · exact hI.2.1.symm.trans_le ((D.supportFiltration.eval2 p).anti (by simpa using ha))
    · exact bot_le
  · rw [D.supportFiltration_degree_eq_sum hp, Filtration2.first_moment_eq_zero2]
    simp
end LocalModels
end AuxiliaryTheory
