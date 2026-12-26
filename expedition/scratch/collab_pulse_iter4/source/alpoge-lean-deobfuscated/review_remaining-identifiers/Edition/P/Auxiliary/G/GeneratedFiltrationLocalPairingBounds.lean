/- Reading edition
Defines rescaleSaturatedFiltration and saturatedIndicator, and over an infinite
field K proves localPairing identities and transfers box, fiber, distance,
geodesic-concavity, and radical bounds to generatedFiltration via Λ.Q f rescaling.
-/

module

public import P.Auxiliary.P.ProjectiveFiltrationFibersAndApproximation
public import P.Auxiliary.I.IntegratedDegreeScalingAndBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace GeneratedLocalPairing

theorem local_pairing_bot (s : OnePoint K) (z : M.F) : ApproximableFamily.localPairing s z (⊥ : ApproximableFamily Λ M) = 0 := by
  rw [← ApproximableFamily.const_bot, ApproximableFamily.extension_basic, Filtration2.indicator_bot, inner_zero_left2]
theorem local_pairing_top (s : OnePoint K) (z : M.F) : ApproximableFamily.localPairing s z (⊤ : ApproximableFamily Λ M) = z.firstMoment := by
  rw [← ApproximableFamily.const_top, ApproximableFamily.extension_basic, Filtration2.inner_indicator_top]
theorem local_pairing_indicator (s : OnePoint K) (z : M.F) (x : ApproximableFamily Λ M) : ProjectiveFiltration.localPairing s z (Filtration2.indicator2 x) = ApproximableFamily.localPairing s z x :=
  Filtration2.integratedDegree_indicator (local_pairing_bot s z) x
theorem local_pairing_smul_right (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration.localPairing s z (a • ξ) = a * ProjectiveFiltration.localPairing s z ξ :=
  Filtration2.integratedDegree_smul (local_pairing_bot s z) a ξ

omit [Infinite K] in
def rescaleSaturatedFiltration (c : SaturatedFiltration M) (a : ℝ) (ha : 0 < a) : SaturatedFiltration M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun _ => mem_range_self _)
  deg _ := c.deg _
  anti _ _ h := c.anti (div_le_div_of_nonneg_right h ha.le)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, div_le_div_of_nonneg_right ht.2 ha.le⟩⟩
    rw [lt_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact ht.1
  low := c.low.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
  high := c.high.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩

theorem generated_filtration_rescale (c : SaturatedFiltration M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (rescaleSaturatedFiltration c a ha).generatedFiltration Λ f = a • c.generatedFiltration Λ f :=
  Filtration2.ext (funext fun b => (Filtration2.smul_step_of_ne_zero ha.ne' (c.generatedFiltration Λ f) b).symm)

omit [Infinite K] in
def saturatedIndicator (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : SaturatedFiltration M where
  step a := if a ≤ 0 then SaturatedFamily.const ⊤ else if a ≤ 1 then 𝔟 else SaturatedFamily.const ⊥
  fin := (toFinite {SaturatedFamily.const ⊤, 𝔟, SaturatedFamily.const ⊥}).subset (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by split_ifs; exacts [(SaturatedFamily.const_finiteDegree_and_degree_zero _).1, h, (SaturatedFamily.const_finiteDegree_and_degree_zero _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : SaturatedFamily M, 𝔠 ≤ SaturatedFamily.const ⊤ := fun 𝔠 e => le_top.trans (SaturatedFamily.const_top_apply e).ge
    have bot : ∀ 𝔠 : SaturatedFamily M, SaturatedFamily.const ⊥ ≤ 𝔠 := fun 𝔠 e => (SaturatedFamily.const_bot_apply e).le.trans bot_le
    dsimp only
    split_ifs <;> first | exact top _ | exact bot _ | exact le_rfl | linarith
  left a := by
    rcases le_or_gt a 0 with h₀ | h₀
    · exact ⟨1, one_pos, fun t ht => by rw [ite_eq_left h₀, ite_eq_left (ht.2.trans h₀)]⟩
    rcases le_or_gt a 1 with h₁ | h₁
    · refine ⟨a, h₀, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁, ite_eq_right (by linarith [ht.1]), ite_eq_left (ht.2.trans h₁)]
    · refine ⟨a - 1, sub_pos.2 h₁, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_right h₁.not_ge, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1])]
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

theorem generated_filtration_indicator (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) (f : ℕ) :
    (saturatedIndicator 𝔟 h).generatedFiltration Λ f = Filtration2.indicator2 (ApproximableFamily.gen Λ f 𝔟 h) := by
  refine ProjectiveFiltration.ext_eval _ _ fun s => Filtration2.ext (funext fun a => ?_)
  change SaturatedFamily.eval2 (if a ≤ 0 then SaturatedFamily.const ⊤ else if a ≤ 1 then 𝔟 else SaturatedFamily.const ⊥) _ =
    ((Filtration2.indicator2 (ApproximableFamily.gen Λ f 𝔟 h)).step a).1 s
  rw [Filtration2.step_indicator]
  split_ifs
  exacts [(SaturatedFamily.eval_const2 ..).trans (ApproximableFamily.top_apply2 s).symm, rfl, (SaturatedFamily.eval_const2 ..).trans (ApproximableFamily.bot_apply2 s).symm]

variable (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem chart_matrix_det_ne_zero : (chartMatrix s).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
omit [Infinite K] in
private theorem qpow_pos : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.qpow_pos f)

private theorem local_pairing_root_chart : c.localPairing (chartMatrix (Λ.down f s)) (Λ.Q f • z) = Λ.Q f * ProjectiveFiltration.localPairing s z (c.generatedFiltration Λ f) := by
  rw [SaturatedFiltration.localPairing_generatedFiltration, mul_div_cancel₀ _ (qpow_pos f).ne']

private theorem sqrt_generic_self_eq_norm : √(c.genericInner c) = norm2 (c.generatedFiltration Λ f) := by
  rw [← SaturatedFiltration.gram_generatedFiltration (Λ := Λ) c c f, inner_self, Real.sqrt_sq (normOf_nonneg _)]

private theorem generic_dist_eq_generated_dist : c.genericDist c' = dist (c.generatedFiltration Λ f) (c'.generatedFiltration Λ f) := by
  rw [SaturatedFiltration.genericDist, ← SaturatedFiltration.gram_generatedFiltration (Λ := Λ) c c f, ← SaturatedFiltration.gram_generatedFiltration (Λ := Λ) c' c' f,
    ← SaturatedFiltration.gram_generatedFiltration (Λ := Λ) c c' f, inner_self, inner_self, ← dist_sq_eq_norm_sq_sub_inner, Real.sqrt_sq dist_nonneg]

private theorem genericFiber_eq : c.eval2 (firstRowKernelVector (chartMatrix (Λ.down f s))) = (c.generatedFiltration Λ f).eval2 s := by
  rw [SaturatedFiltration.eval_generatedFiltration]
  rcases kernelVector_chartMatrix_eq_or_neg (Λ.down f s) with e | e
  · rw [e]
  · refine Filtration2.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).eval_smul_of_ne_zero _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_generic_fiber_inner :
    Tendsto (fun v : OnePoint K => pairing2 z (c.eval2 (point2 v))) cofinite (𝓝 (pairing2 (ProjectiveFiltration.constantLift Λ z) (c.generatedFiltration Λ f))) := by
  have := (ProjectiveFiltration.tendsto_gram_eval (ProjectiveFiltration.constantLift Λ z) (c.generatedFiltration Λ f)).comp
    (Function.LeftInverse.injective (Λ.down_up2 f)).tendsto_cofinite
  simpa only [Function.comp_def, ProjectiveFiltration.eval_constantLift, SaturatedFiltration.eval_generatedFiltration, Λ.down_up2] using this

theorem local_pairing_add_inner_le_box : ProjectiveFiltration.localPairing s z (c.generatedFiltration Λ f) + pairing2 (ProjectiveFiltration.constantLift Λ z') (c.generatedFiltration Λ f) ≤ ProjectiveFiltration.localPairing s (z ⊞₂ z') (c.generatedFiltration Λ f) := by
  have := c.local_pairing_add_limit_le (chart_matrix_det_ne_zero (Λ.down f s)) (Λ.Q f • z) (Λ.Q f • z') (tendsto_generic_fiber_inner (Λ := Λ) c f _)
  rw [← smul_box, local_pairing_root_chart, local_pairing_root_chart, ProjectiveFiltration.constantLift_smul, inner_smul_left2, ← mul_add] at this
  exact le_of_mul_le_mul_left this (qpow_pos f)

theorem local_pairing_le_fiber_inner : ProjectiveFiltration.localPairing s z (c.generatedFiltration Λ f) ≤ pairing2 z ((c.generatedFiltration Λ f).eval2 s) := by
  have := c.local_pairing_le_fiber_gram (chart_matrix_det_ne_zero (Λ.down f s)) (Λ.Q f • z)
  rw [local_pairing_root_chart, genericFiber_eq, inner_smul_left2] at this
  exact le_of_mul_le_mul_left this (qpow_pos f)

theorem local_pairing_mixed_sub_le : (ProjectiveFiltration.localPairing s z (c.generatedFiltration Λ f) - ProjectiveFiltration.localPairing s z' (c.generatedFiltration Λ f)) -
    (ProjectiveFiltration.localPairing s z (c'.generatedFiltration Λ f) - ProjectiveFiltration.localPairing s z' (c'.generatedFiltration Λ f)) ≤ dist z z' * dist (c.generatedFiltration Λ f) (c'.generatedFiltration Λ f) := by
  have := c.local_pairing_mixed_diff_le (chart_matrix_det_ne_zero (Λ.down f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [local_pairing_root_chart, local_pairing_root_chart, local_pairing_root_chart, local_pairing_root_chart, MetricCone.dist_smul_smul, generic_dist_eq_generated_dist (Λ := Λ) c c' f, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc] at this
  exact le_of_mul_le_mul_left this (qpow_pos f)

theorem local_pairing_sub_le_dist_mul_norm2 : ProjectiveFiltration.localPairing s z (c.generatedFiltration Λ f) - ProjectiveFiltration.localPairing s z' (c.generatedFiltration Λ f) ≤ dist z z' * norm2 (c.generatedFiltration Λ f) := by
  have := c.local_pairing_sub_le_dist_mul_norm (chart_matrix_det_ne_zero (Λ.down f s)) (Λ.Q f • z) (Λ.Q f • z')
  rw [local_pairing_root_chart, local_pairing_root_chart, MetricCone.dist_smul_smul, sqrt_generic_self_eq_norm (Λ := Λ) c f, ← mul_sub, mul_assoc] at this
  exact le_of_mul_le_mul_left this (qpow_pos f)

theorem geodesic_concave_local_pairing : isGeodesicConcave fun z => ProjectiveFiltration.localPairing s z (c.generatedFiltration Λ f) := fun z z' t ht => by
  have := c.local_pairing_concave (chart_matrix_det_ne_zero (Λ.down f s)) (Λ.Q f • z) (Λ.Q f • z') t ht
  rw [← MetricCone.smul_geodesic _ _ _ ht, local_pairing_root_chart, local_pairing_root_chart, local_pairing_root_chart, mul_left_comm, mul_left_comm t, ← mul_add] at this
  exact le_of_mul_le_mul_left this (qpow_pos f)

theorem inner_sub_radical_le_pairing_sub : pairing2 (c.generatedFiltration Λ f) (c'.generatedFiltration Λ f) - √(dist z z' ^ 2 + norm2 (c.generatedFiltration Λ f) ^ 2 -
    2 * (ProjectiveFiltration.localPairing s z' (c.generatedFiltration Λ f) - ProjectiveFiltration.localPairing s z (c.generatedFiltration Λ f))) * norm2 (c'.generatedFiltration Λ f) ≤
      ProjectiveFiltration.localPairing s z' (c'.generatedFiltration Λ f) - ProjectiveFiltration.localPairing s z (c'.generatedFiltration Λ f) := by
  have := (rescaleSaturatedFiltration c (Λ.Q f) (Λ.qpow_pos f)).local_pairing_diff_lower_bound (chart_matrix_det_ne_zero (Λ.down f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [local_pairing_root_chart, local_pairing_root_chart, local_pairing_root_chart, local_pairing_root_chart, sqrt_generic_self_eq_norm (Λ := Λ) c' f, ← SaturatedFiltration.gram_generatedFiltration (Λ := Λ) _ _ f,
    ← SaturatedFiltration.gram_generatedFiltration (Λ := Λ) _ _ f, generated_filtration_rescale c (Λ.qpow_pos f), local_pairing_smul_right, local_pairing_smul_right, inner_self, normOf_smul,
    inner_smul_left2, MetricCone.dist_smul_smul] at this
  have root : ∀ d n u v : ℝ, √((Λ.Q f * d) ^ 2 + (Λ.Q f * n) ^ 2 - 2 * (Λ.Q f * (Λ.Q f * u) - Λ.Q f * (Λ.Q f * v))) =
      Λ.Q f * √(d ^ 2 + n ^ 2 - 2 * (u - v)) := fun d n u v => by
    rw [← Real.sqrt_sq (qpow_pos (Λ := Λ) f).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (qpow_pos f).le]
    congr 1
    ring
  rw [root, mul_assoc, ← mul_sub, ← mul_sub] at this
  exact le_of_mul_le_mul_left this (qpow_pos f)

end GeneratedLocalPairing
end LocalModels
end AuxiliaryTheory
