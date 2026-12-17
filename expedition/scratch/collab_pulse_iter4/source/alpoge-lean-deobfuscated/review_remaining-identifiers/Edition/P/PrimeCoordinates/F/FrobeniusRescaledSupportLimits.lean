/- Reading edition
Shows that rescaled truncations converge, that chart matrix rows annihilate model points
with nonzero kernel vectors, and bounds limits of Frobenius-rescaled support filtrations
by local pairings at points outside the chosen set.
-/

module
public import P.Auxiliary.S.SupportingFiltrationLimitsAndFrobenius
public import P.PrimeCoordinates.S.SupportFiberLimitReparametrization
import P.Auxiliary.O.OppositeFiltrationsAndCellSplits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
namespace FrobeniusTheory
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (Λ : FrobeniusData K)

def component2 (f : ℕ) (x : TriBits M) : TriBits M := (Λ.Q f)⁻¹ • normalizeTrunc (f * Λ.q ^ f) (Λ.Q f • x)

theorem smul_rvFiltration (f : ℕ) (x : TriBits M) : Λ.Q f • component2 Λ f x = normalizeTrunc (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [component2, smul_smul, mul_inv_cancel₀ (Λ.qpow_pos f).ne', one_smul]

theorem dist_shiftedStep_le2 (f : ℕ) (x : TriBits M) : dist (component2 Λ f x) x ≤
    √M.mass2 / Λ.Q f + dist (x.truncate2 f) x := by
  have hQ : Λ.Q f ≠ 0 := (Λ.qpow_pos f).ne'
  have hR : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by simp [FrobeniusData.Q, mul_comm]
  have h1 : dist (component2 Λ f x) (x.truncate2 f) ≤ √M.mass2 / Λ.Q f := by
    calc dist (component2 Λ f x) (x.truncate2 f)
        = dist ((Λ.Q f)⁻¹ • (Λ.Q f • x.truncate2 f).discretize 1 0 one_pos)
            ((Λ.Q f)⁻¹ • Λ.Q f • x.truncate2 f) := by
          rw [component2, normalizeTrunc, hR, Filtration2.truncate_smul hQ, inv_smul_smul₀ hQ]
      _ = (Λ.Q f : ℝ)⁻¹ * dist (Λ.Q f • x.truncate2 f) ((Λ.Q f • x.truncate2 f).discretize 1 0 one_pos) := by
          rw [MetricCone.dist_smul_smul, dist_comm, NNReal.coe_inv]
      _ ≤ (Λ.Q f : ℝ)⁻¹ * (1 * √M.mass2) := by
          gcongr
          exact Filtration2.dist_discretize_le one_pos _
      _ = √M.mass2 / Λ.Q f := by rw [one_mul, div_eq_inv_mul]
  linarith [dist_triangle (component2 Λ f x) (x.truncate2 f) x]

theorem tendsto_rescaled_truncation (hq : 1 < Λ.q) (x : TriBits M) : Tendsto (component2 Λ · x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hQ : Tendsto (fun f : ℕ => ((Λ.Q f : ℝ≥0) : ℝ)) atTop atTop := by
    simp only [FrobeniusData.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq)
  have hDistTendstoZero : Tendsto (fun f : ℕ => dist (x.truncate2 f) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((Filtration2.tendsto_truncate x).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun _ => dist_nonneg) (fun f => dist_shiftedStep_le2 Λ f x)
    (by simpa using ((tendsto_const_nhds (x := √M.mass2)).div_atTop hQ).add hDistTendstoZero)

private theorem tendsto_const_smul {a : ℝ≥0} {u : ℕ → TriBits M} {y : TriBits M} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n => a • u n) atTop (𝓝 (a • y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  simpa [MetricCone.dist_smul_smul] using hu.const_mul (a : ℝ)

private theorem chartMatrix_mul_point_eq_zero (u : OnePoint K) : chartMatrix u 0 0 * (point2 u).1 + chartMatrix u 0
    1 * (point2 u).2 = 0 := by
  induction u using OnePoint.rec <;> simp [chartMatrix, point2]

private theorem kernelVector_chartMatrix_ne_zero (t : OnePoint K) : kernelVector (chartMatrix t) ≠ 0 := by
  induction t using OnePoint.rec <;> simp [kernelVector, chartMatrix, Prod.ext_iff]

private theorem chartMatrix_kernel_ne_zero_of_ne {u t : OnePoint K} (h : u ≠ t) :
    chartMatrix u 0 0 * (kernelVector (chartMatrix t)).1 + chartMatrix u 0 1 * (kernelVector (chartMatrix t)).2 ≠ 0 := by
  induction u using OnePoint.rec <;> induction t using OnePoint.rec
  · exact absurd rfl h
  all_goals simp_all [kernelVector, chartMatrix, add_neg_eq_zero, eq_comm]

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M)

def map_mem2 (f : ℕ) : ProjectiveFiltration Λ M := (Λ.Q f)⁻¹ • (scaledSupportData Λ N z f).supportFiltration.generatedFiltration Λ f

theorem generic_fiber_rescaled_generated (f : ℕ) (s : OnePoint K) : (map_mem2 Λ N z f).eval2 s = rescaledSupportFiber Λ N z s f := by
  rw [map_mem2, ProjectiveFiltration.eval_smul_of_ne_zero, SaturatedFiltration.genericFiber_generatedFiltration, rescaledSupportFiber]

theorem rescaled_generated_satisfies_condition (f : ℕ) : ProjectiveFiltration.IsSupportingFiltration N (fun v => component2 Λ f (z v)) (map_mem2 Λ N z f) := by
  classical
  have hQSmulIterateEq : Λ.Q f • ProjectiveFiltration.iterateFrobenius2^[f] (map_mem2 Λ N z f) = (scaledSupportData Λ N z f).supportFiltration.generatedFiltration Λ 0 := by
    refine ProjectiveFiltration.ext_genericFiber _ _ fun s => ?_
    rw [ProjectiveFiltration.eval_smul_of_ne_zero, LocalModels.FrobeniusTheory.genericFiber_iterate_frobenius, generic_fiber_rescaled_generated, rescaledSupportFiber, smul_smul,
      mul_inv_cancel₀ (Λ.qpow_pos f).ne', one_smul, FrobeniusData.down_up2, SaturatedFiltration.genericFiber_generatedFiltration]
    simp
  have H := Data2.supportFiltration_supports_score (scaledSupportData Λ N z f) Λ (N.image (Λ.onePointInverseIterate f))
      (fun v => Λ.Q f • component2 Λ f (z (Λ.up f v)))
    (fun v => ((N.image (Λ.onePointInverseIterate f)).equivFin.symm v : OnePoint K))
    (fun v => ⟨fun hMemImage => ⟨(N.image (Λ.onePointInverseIterate f)).equivFin ⟨v, hMemImage⟩, by simp⟩,
      by rintro ⟨w, rfl⟩; exact ((N.image (Λ.onePointInverseIterate f)).equivFin.symm w).2⟩)
    (fun v => chartMatrix_mul_point_eq_zero _) (fun v => (smul_rvFiltration Λ f _).symm)
  rw [← hQSmulIterateEq] at H
  exact LocalModels.FrobeniusTheory.descend_filtration_condition f H

omit [Infinite K] in
theorem eval_neg_point_eq_eval_point (c : SaturatedFiltration M) (s : OnePoint K) : c.eval2 (kernelVector (chartMatrix s)) = c.eval2 (point2 s) := by
  induction s using OnePoint.rec with
  | infty =>
    have h : kernelVector (chartMatrix (OnePoint.infty : OnePoint K)) = (-1 : K) • point2 OnePoint.infty := by
      simp [kernelVector, chartMatrix, point2]
    refine Filtration2.ext (funext fun a => ?_)
    simp only [SaturatedFiltration.eval2, IsFiltration.toFiltration_step, h]
    exact SaturatedFamily.eval_smul_of_ne_zero _ _ (by norm_num)
  | coe a => simp [kernelVector, chartMatrix, point2]

omit [Infinite K] in
theorem scaled_data_adapted_outside {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (scaledSupportData Λ N z f).IsAdapted (kernelVector (chartMatrix (Λ.onePointInverseIterate f s))) := by
  classical
  refine ⟨kernelVector_chartMatrix_ne_zero _, fun v => ?_⟩
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.onePointInverseIterate f)).equivFin.symm v).2
  show chartMatrix _ 0 0 * _ + chartMatrix _ 0 1 * _ ≠ 0
  refine chartMatrix_kernel_ne_zero_of_ne ?_
  rw [← hwv]
  exact fun e => hs (LocalModels.FrobeniusTheory.frobeniusRoot_injective f e ▸ hw)

theorem gram_div_le_local_pairing_generated (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0)
    (f : ℕ) (c : SaturatedFiltration M) :
    pairing2 (map_mem2 Λ N z f) (c.generatedFiltration Λ f) / ξ ≤ ProjectiveFiltration.localPairing s (ξ⁻¹ • rescaledSupportFiber Λ N z s f) (c.generatedFiltration Λ f) := by
  classical
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.qpow_pos f
  have hcard : (N.image (Λ.onePointInverseIterate f)).card = N.card :=
    Finset.card_image_of_injective _ (LocalModels.FrobeniusTheory.frobeniusRoot_injective f)
  have key := degree_div_le_eval (scaledSupportData Λ N z f) (by rw [hcard]; exact h2)
      (by rw [det_chartMatrix]; exact one_ne_zero)
    (scaled_data_adapted_outside Λ N z hs f) ξ (by rw [hcard]; exact hξ) h0 c
  rw [eval_neg_point_eq_eval_point] at key
  have hs' : Λ.Q f * ξ⁻¹ * (Λ.Q f)⁻¹ = ξ⁻¹ := by field_simp [(Λ.qpow_pos f).ne']
  rw [map_mem2, MetricCone.inner_smul_left2, SaturatedFiltration.gram_generatedFiltration, SaturatedFiltration.localPairing_generatedFiltration, rescaledSupportFiber, smul_smul, smul_smul, hs',
    NNReal.coe_inv, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, inv_mul_eq_div]
  gcongr

theorem exists_generated_approximation (η : ProjectiveFiltration Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → SaturatedFiltration M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).generatedFiltration Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ hc _ using fun n : ℕ => ProjectiveFiltration.exists_analytic_tangent_curve η η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  exact (dist_comm _ _).trans_le (hc n)

theorem gram_div_le_local_pairing_limit {h : ProjectiveFiltration Λ M} (hh : Tendsto (map_mem2 Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card)
    {s : OnePoint K}
    (hs : s ∉ N) {x : TriBits M} (hx : Tendsto (rescaledSupportFiber Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0}
        (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : ProjectiveFiltration Λ M) : pairing2 h η / ξ ≤ ProjectiveFiltration.localPairing s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := exists_generated_approximation Λ η
  have hl : Tendsto (fun n => pairing2 (map_mem2 Λ N z (f n)) ((c n).generatedFiltration Λ (f n)) / ξ) atTop
      (𝓝 (pairing2 h η / ξ)) :=
    (LocalModels.FrobeniusTheory.tendsto_scaled_inner (hh.comp hf) hc).div_const _
  have hr := LocalModels.FrobeniusTheory.tendsto_localPairing s (tendsto_const_smul (a := ξ⁻¹) (hx.comp hf)) hc
  exact le_of_tendsto_of_tendsto' hl hr fun n => gram_div_le_local_pairing_generated Λ N z h2 hs hξ h0 (f n) (c n)

end FrobeniusTheory
end AuxiliaryTheory.PrimeCoordinates
