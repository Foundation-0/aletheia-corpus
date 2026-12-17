/- Reading edition
Proves properties of generic fibers of projective filtrations, including mass and norm
preservation, pairing monotonicity, contraction, constant lifts, and approximation of
filtrations by filtrations generated from saturated families.
-/

module
public import P.Auxiliary.P.ProjectiveFiltrationOperations
import P.Auxiliary.S.SaturatedFiltrationApproximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace ProjectiveFiltration
variable (ξ η : ProjectiveFiltration Λ M) (s : OnePoint K) (z z' : M.F)
theorem exists_analytic_tangent_curve {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.generatedFiltration Λ f) ≤ ε ∧ dist η (c'.generatedFiltration Λ f) ≤ ε :=
  ((eventually_ge_atTop f₀).and ((StepIntegrability.eventually_exists_generated_approx ξ hε).and
    (StepIntegrability.eventually_exists_generated_approx η hε))).exists.imp
      fun _ ⟨hf, ⟨c, hc⟩, c', hc'⟩ => ⟨hf, c, c', hc, hc'⟩
theorem exists_approx_with_degree_bound (h : ξ.HasFiniteDegree2) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : SaturatedFiltration M, dist ξ (c.generatedFiltration Λ f) ≤ ε ∧ c.degree4 / Λ.Q f ≤ ξ.degree4 + ε :=
  ((eventually_ge_atTop f₀).and (StepIntegrability.eventually_generated_approx_degree_le h hε)).exists
theorem extendedDegree_le_liminf (x : ℕ → ProjectiveFiltration Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.extendedDegree ≤ liminf (fun n => (x n).extendedDegree) atTop :=
  le_of_forall_lt_imp_le_of_dense fun d hd =>
    le_liminf_of_le (h := (h.eventually (StepIntegrability.lowerSemicontinuous_extendedDegree ξ d hd)).mono fun _ => le_of_lt)
theorem measure_genericFiber : (ξ.eval2 s).extendedGroupLaw = ξ.extendedGroupLaw := Filtration2.distribution_map _ _ _ ξ
theorem normFromZero_genericFiber : norm2 (ξ.eval2 s) = norm2 ξ := (Filtration2.inner_le_map_and_norm_map _ _ _ ξ ξ).2
theorem eval_smul_of_ne_zero (a : ℝ≥0) : (a • ξ).eval2 s = a • ξ.eval2 s := Filtration2.map_smul2 _ _ _ a ξ
theorem gram_le_gram_genericFiber : pairing2 ξ η ≤ pairing2 (ξ.eval2 s) (η.eval2 s) := (Filtration2.inner_le_map_and_norm_map _ _ _ ξ η).1
theorem dist_genericFiber_le : dist (ξ.eval2 s) (η.eval2 s) ≤ dist ξ η := by
  simpa [ProjectiveFiltration.eval2] using (Filtration2.lipschitz_map (ApproximableFamily.ev s) (ApproximableFamily.val_apply2 s) (ApproximableFamily.top_apply2 s)).dist_le_mul ξ η
theorem tendsto_gram_genericFiber : Tendsto (fun s => pairing2 (ξ.eval2 s) (η.eval2 s)) cofinite (𝓝 (pairing2 ξ η)) :=
  Filtration2.tendsto_gram_map (fun s : OnePoint K => ApproximableFamily.ev (Λ := Λ) (M := M) s) ApproximableFamily.val_apply2 ApproximableFamily.top_apply2
    ApproximableFamily.tendsto_val_inf_apply ξ η
theorem genericFiber_box_of_gram_le (h : pairing2 (ξ.eval2 s) (η.eval2 s) ≤ pairing2 ξ η) : eval2 (ξ ⊞₂ η) s = ξ.eval2 s ⊞₂ η.eval2 s :=
  Filtration2.map_box_of_inner_eq _ _ _ ξ η (h.antisymm (gram_le_gram_genericFiber ξ η s))
theorem ext_genericFiber (h : ∀ s, ξ.eval2 s = η.eval2 s) : ξ = η :=
  Filtration2.ext (funext fun a => ApproximableFamily.ext fun s => congrArg (Filtration2.step · a) (h s))
theorem genericFiber_constantLift : (constantLift Λ z).eval2 s = z := Filtration2.ext (funext fun a => (Filtration2.step_map _ _ _ _ a).trans rfl)
theorem gram_constantLift : pairing2 (constantLift Λ z) (constantLift Λ z') = pairing2 z z' := Filtration2.inner_map _ _ _ (fun a b => ApproximableFamily.const_inf a b) z z'
theorem constantLift_smul (a : ℝ≥0) : constantLift Λ (a • z) = a • constantLift Λ z := Filtration2.map_smul2 _ _ _ a z
theorem extendedDegree_constantLift : (constantLift Λ z).extendedDegree = 0 :=
  (lintegral_congr fun a => ApproximableFamily.energy_basic_eq_zero (z.step a)).trans lintegral_zero
end ProjectiveFiltration
namespace SaturatedFiltration
variable (c c' : SaturatedFiltration M) (f : ℕ)
theorem genericFiber_generatedFiltration (s : OnePoint K) : (c.generatedFiltration Λ f).eval2 s = c.eval2 (point2 (Λ.onePointInverseIterate f s)) :=
  Filtration2.ext (funext fun a => (Filtration2.step_map _ _ _ _ a).trans rfl)
theorem gram_generatedFiltration : pairing2 (c.generatedFiltration Λ f) (c'.generatedFiltration Λ f) = c.genericInner c' := by
  have inj : Function.Injective fun s : K => Λ.up f s := fun a b e => by
    simpa [FrobeniusData.down_up2] using congrArg (Λ.onePointInverseIterate f) e
  have lim := (ProjectiveFiltration.tendsto_gram_genericFiber (c.generatedFiltration Λ f) (c'.generatedFiltration Λ f)).comp inj.tendsto_cofinite
  rw [SaturatedFiltration.genericInner]
  refine (lim.congr fun s => ?_).limUnder_eq.symm
  simp [genericFiber_generatedFiltration, FrobeniusData.down_up2]
  rfl
theorem localPairing_generatedFiltration (s : OnePoint K) (z : M.F) :
    ProjectiveFiltration.localPairing s z (c.generatedFiltration Λ f) = c.localPairing (chartMatrix (Λ.onePointInverseIterate f s)) (Λ.Q f • z) / Λ.Q f := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := by simp [FrobeniusData.Q, Λ.q_pos.ne']
  set g := chartMatrix (Λ.onePointInverseIterate f s)
  have e : ∀ a, (c.step a).localPairing g (Λ.Q f • z) = ApproximableFamily.localPairing s z ((c.generatedFiltration Λ f).step
      a) * Λ.Q f := fun a => by
    simp [g, SaturatedFiltration.generatedFiltration, ApproximableFamily.extension_gen, SaturatedFamily.normalizedEvalAt, hQ]
  have constantLift : ∀ a S, c.step a = SaturatedFamily.const S → (SaturatedFamily.const S).localPairing g (Λ.Q f • z) = Λ.Q f * pairing2 (Filtration2.indicator2
      S) z :=
    fun a S hS => by
      rw [← hS, e]
      simp [SaturatedFiltration.generatedFiltration, StepIntegrability.gen_eq_constantLift_of_eq_const hS, ApproximableFamily.extension_basic, mul_comm]
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  have top := (constantLift a₀ ⊤ h₀).trans (by rw [Filtration2.inner_indicator_top])
  have bot : (SaturatedFamily.const ⊥ : SaturatedFamily M).localPairing g (Λ.Q f • z) = 0 := by simp [constantLift a₁ ⊥ h₁, Filtration2.indicator_bot]
  have eq : ∀ a, ApproximableFamily.localPairing s z ((c.generatedFiltration Λ f).step a) - (if a ≤ 0 then ApproximableFamily.localPairing s z (⊤ : ApproximableFamily Λ M) else
      0) =
      ((c.step a).localPairing g (Λ.Q f • z) - if a ≤ 0 then (SaturatedFamily.const ⊤ : SaturatedFamily M).localPairing g (Λ.Q f • z) else
          0) / Λ.Q f :=
    fun a => by
      rw [e, top, ← ApproximableFamily.const_top, ApproximableFamily.extension_basic, Filtration2.inner_indicator_top]
      split_ifs <;> simp [sub_div, hQ]
  have int := (StepIntegrability.integrable_step c (fun b => b.localPairing g (Λ.Q f • z)) bot).div_const (Λ.Q f
      : ℝ)
  rw [ProjectiveFiltration.localPairing, Filtration2.integratedDegree_eq_integral_of_int (int.congr (ae_of_all _ fun a => (eq a).symm)), SaturatedFiltration.localPairing, ←
      integral_div]
  refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun a (ha : a ≠ 0) => ?_)
  beta_reduce
  rw [eq, top, Filtration2.degree_smul]
  rcases ha.lt_or_gt with h | h <;> simp [h, h.le, h.not_ge, h.le.not_gt]
theorem generatedFiltration_finite_degree_le : (c.generatedFiltration Λ f).HasFiniteDegree2 ∧ (c.generatedFiltration Λ f).degree4 ≤ c.degree4 / Λ.Q f := by
  have le : (c.generatedFiltration Λ f).extendedDegree ≤ ENNReal.ofReal (c.degree4 / Λ.Q f) := by
    rw [SaturatedFiltration.degree4, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((StepIntegrability.integrable_step_degree
        c).div_const _)
      (ae_of_all _ fun a => div_nonneg (c.step a).degree_nonneg (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => ApproximableFamily.energy_gen_le f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le, ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun a => (c.step a).degree_nonneg) (Λ.Q f).coe_nonneg) le⟩
end SaturatedFiltration
end LocalModels
end AuxiliaryTheory
