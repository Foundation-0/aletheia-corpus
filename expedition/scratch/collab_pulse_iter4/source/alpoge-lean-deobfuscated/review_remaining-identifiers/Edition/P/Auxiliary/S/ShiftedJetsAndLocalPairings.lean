/- Reading edition
Proves box-sum, distance, and geodesic identities for shiftedJetFiltration, expresses
localPairing for invertible g as a normalized jet-pairing limit, and derives
truncation, averaging, shift, monotonicity, invariance, and Frobenius pullback scaling.
-/

module

public import P.Auxiliary.S.SaturatedFiltrationsAndJetPairings
import P.Auxiliary.L.LocalPairingByShiftedDiscretization

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section EvaluationDefects
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 otherFamily2 : SaturatedFamily M) (c c' : SaturatedFiltration M)
theorem shiftedJetFiltration_box (z z' : M.F) (q : ℕ) : shiftedJetFiltration (z ⊞₂ z') q = shiftedJetFiltration z q ⊞₂ coordinateFiltration fun _ => z' := by
  simp only [shiftedJetFiltration, box_coordinateFiltration, Filtration2.box_translate_left]
theorem dist_shiftedJetFiltration_sq (z z' : M.F) (q : ℕ) : dist (shiftedJetFiltration z q) (shiftedJetFiltration z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [dist_shiftedJetFiltration, mul_pow, Real.sq_sqrt q.cast_nonneg]
theorem shiftedJetFiltration_geodesic (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shiftedJetFiltration (interp z z' t) q = interp (shiftedJetFiltration z q) (shiftedJetFiltration z' q) t := by
  simp only [shiftedJetFiltration, coordinateFiltration_interpolate _ _ ht, isometry_map_geodesic (Filtration2.isometry_shift _) z z' ht]
theorem SaturatedFiltration.genericFiber_measure_eq {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.eval2 p).marginalMeasure = (c.eval2 p').marginalMeasure :=
  Filtration2.filtrationLaw_eq_of_tail _ fun a => (Filtration2.distribution_Ici _ a).trans (((c.step a).dim_eval_eq_growthRate hp').trans ((c.step a).dim_eval_eq_growthRate hp).symm)
theorem SaturatedFiltration.degree_nonneg : 0 ≤ c.degree4 := integral_nonneg fun a => (c.step a).degree_nonneg
include hg
theorem SaturatedFamily.tendsto_localPairing (z : M.F) : Tendsto (fun q : ℕ => (pairing2 (shiftedJetFiltration z q) (Filtration2.indicator2 (𝔟.jets g q)) -
    pairing2 (shiftedJetFiltration (0 : M.F) q) (Filtration2.indicator2 (𝔟.jets g q))) / q) atTop (𝓝 (𝔟.localPairing g z)) := 𝔟.tendsto_jetPairing_div hg z
theorem SaturatedFiltration.tendsto_localPairing (z : M.F) : Tendsto (fun q : ℕ => (pairing2 (shiftedJetFiltration z q) (c.jets g hg q) -
    pairing2 (shiftedJetFiltration (0 : M.F) q) (c.jets g hg q)) / q) atTop (𝓝 (c.localPairing g z)) := by
  simpa only [(c.jetPairing_eq_integral hg z _).2, integral_div] using c.tendsto_normalized_jet_integral hg z
theorem SaturatedFamily.localPairing_eq_truncated {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) : 𝔟.localPairing g z = 𝔟.truncatedLocalPairing g z R :=
  𝔟.localPairing_eq_truncated_of_integer hg hz
theorem SaturatedFiltration.localPairing_eq_truncated {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) : c.localPairing g z = c.truncatedLocalPairing g z R := by
  simp only [SaturatedFiltration.localPairing, SaturatedFiltration.truncatedLocalPairing, SaturatedFamily.localPairing_eq_truncated hg _ hz]
theorem SaturatedFamily.localPairing_eq_integral_discretize (z : M.F) :
    𝔟.localPairing g z = ∫ θ in (0 : ℝ)..1, 𝔟.localPairing g ((z.translate2 θ).discretize 1 0 one_pos) := 𝔟.localPairing_eq_discretized_average hg z
theorem SaturatedFamily.extension_zero : 𝔟.localPairing g 0 = 0 := 𝔟.localPairing_zero hg
theorem SaturatedFamily.extension_shift (z : M.F) (a : ℝ) : 𝔟.localPairing g (z.translate2 a) = 𝔟.localPairing g z + a * 𝔟.growthRate :=
  𝔟.localPairing_eq_add_of_jetEnergy hg hg (𝔟.jetEnergy_translate hg z a)
theorem SaturatedFamily.localPairing_const (S : M.Sub Unit) (z : M.F) : (SaturatedFamily.const S).localPairing g z = pairing2 (Filtration2.indicator2 S) z := by
  have := (SaturatedFamily.const S).localPairing_eq_add_of_jetEnergy hg hg (z := 0) (z' := z) (m := pairing2 (Filtration2.indicator2 S) z) fun q => by
    rw [SaturatedFamily.jetEnergy_const hg, SaturatedFamily.jetPairing_zero, zero_add]
  rwa [SaturatedFamily.extension_zero hg, zero_add] at this
theorem SaturatedFamily.localPairing_mono2 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.localPairing g z ≤ 𝔟.localPairing g z' :=
  𝔟.localPairing_mono hg h
theorem SaturatedFamily.extension_sub_mono (hFamily14 : otherFamily2 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.localPairing g z - otherFamily2.localPairing g z ≤ 𝔟.localPairing g z' - otherFamily2.localPairing g z' := by
  have := le_of_tendsto_of_tendsto' ((otherFamily2.tendsto_jetPairing_div hg z').sub (otherFamily2.tendsto_jetPairing_div hg z))
    ((𝔟.tendsto_jetPairing_div hg z').sub (𝔟.tendsto_jetPairing_div hg z)) fun q => by
      simpa only [← sub_div] using div_le_div_of_nonneg_right (𝔟.jetEnergy_sub_le_of_le otherFamily2 hFamily14 h q) q.cast_nonneg
  linarith
theorem SaturatedFamily.localPairing_eq_of_first_row_smul {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.localPairing g' z = 𝔟.localPairing g z := by
  simpa using 𝔟.localPairing_eq_add_of_jetEnergy hg hg' (m := 0) fun q => by rw [𝔟.jetEnergy_eq_of_first_row_proportional hg hg' h, zero_mul, add_zero]
theorem SaturatedFamily.extension_of_step_window {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.localPairing g z = pairing2 (Filtration2.indicator2 (𝔟.eval2 (firstRowKernelVector g))) z := by
  have rk : FiniteRankModel.relativeDimension (𝔟.eval2 (firstRowKernelVector g)) = 𝔟.growthRate := 𝔟.dim_eval_eq_growthRate fun h => hg (by
    rw [firstRowKernelVector, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have hResult := 𝔟.localPairing_eq_genericFiber_gram hg (z := z.translate2 (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.extension_shift hg, Filtration2.inner_translate_right, Filtration2.firstMoment_indicator, FiniteRankModel.val_eq_dim, rk] at hResult
  exact add_right_cancel hResult
set_option linter.unusedSectionVars false in
theorem SaturatedFamily.local_pairing_change_coordinates (γ : GL (Fin 2) K) (z : M.F) : (𝔟.changeCoordinates γ).localPairing (g * γ) z = 𝔟.localPairing g z := by
  simp only [SaturatedFamily.localPairing, SaturatedFamily.jets_change_coordinates]
theorem SaturatedFamily.local_pairing_hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) (z : M.F) :
    (𝔟.hom φ).localPairing g (FiniteRankModel.mapFiltration φ hφ z) = 𝔟.localPairing g z := by
  simpa using 𝔟.localPairing_eq_add_of_jetEnergy hg hg (m := 0) fun q => by rw [𝔟.jetEnergy_map_of_dim_preserving φ hφ, zero_mul, add_zero]
omit hg in
theorem SaturatedFamily.localPairing_pull_smul (Λ : FrobeniusData K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).localPairing (chartMatrix s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.localPairing (chartMatrix (Λ.up 1 s)) z := by
  have det : ∀ v : OnePoint K, (chartMatrix v).det ≠ 0 := fun v => by rw [det_chartMatrix]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendsto_jetPairing_div (det s) _).comp (tendsto_id.const_mul_atTop' Λ.q_pos))
    (((𝔟.tendsto_jetPairing_div (det _) z).const_mul _).congr fun m => ?_)
  rw [Function.comp_apply, id, 𝔟.jetEnergy_pull_frobenius, Nat.cast_mul, mul_div_mul_left _ _ hq, mul_div_assoc]
end EvaluationDefects
end LocalModels
end AuxiliaryTheory
