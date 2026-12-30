import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.DirichletMeans
open GeneralLinearForms.LanglandsGroupStatements.Pair (bd_const bd_add bd_smul bd_sub bounded_mul_conj bd_sum)

namespace Lim
variable {k : Type} [Field k] [NumberField k]

theorem conv (U : Ultrafilter ℝ) (hU : (U : Filter ℝ) ≤ 𝓝[>] 1) {φ : Pl k → ℂ} (h : Bd φ) : ∃ c, Tendsto (mean ∅ φ) U (𝓝 c) := by
  obtain ⟨C, hC⟩ := h
  have t := (continuous_re.tendsto _).comp ((auxiliary_assembly_step_holds k).mul _ _ (C : ℂ) (auxiliary_assembly_step_holds k).one)
  have b : Bd fun _ : Pl k => (C : ℂ) * 1 := bd_const _
  have e : ∀ᶠ σ in 𝓝[>] (1 : ℝ), mean ∅ φ σ ∈ Metric.closedBall (0 : ℂ) (C + 1) := by
    filter_upwards [self_mem_nhdsWithin, t.eventually (gt_mem_nhds (show ((C : ℂ) * 1).re < C + 1 by simp))] with σ h1 h2
    have hσ : (1 : ℝ) < σ := h1
    simp only [Function.comp] at h2
    rw [(re_mean_eq_tsum b hσ).2] at h2
    rw [mem_closedBall_zero_iff, mean_eq_tsum_dirichletMeanWeight, norm_mul, Complex.norm_of_nonneg (by linarith)]
    refine (mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (re_mean_eq_tsum b hσ).1.hasSum fun v => ?_) (by linarith)).trans h2.le
    rw [norm_mul_dirichletMeanWeight]
    exact mul_le_mul_of_nonneg_right (by simpa using hC v) (dirichletMeanWeight_nonneg σ v)
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) (C + 1)).ultrafilter_le_nhds (U.map (mean ∅ φ)) (by
    rw [le_principal_iff, Ultrafilter.coe_map]
    exact hU e)
  exact ⟨c, hc⟩

theorem along (U : Ultrafilter ℝ) (hU : (U : Filter ℝ) ≤ 𝓝[>] 1) : ∃ M : (Pl k → ℂ) → ℂ, ∀ φ, Bd φ → Tendsto (mean ∅ φ) U (𝓝 (M φ)) :=
  ⟨fun φ => limUnder U (mean ∅ φ), fun _ h => tendsto_nhds_limUnder (conv U hU h)⟩

theorem api {M : (Pl k → ℂ) → ℂ} (h : IsLim M) : MeanOverPlacesRules M := by
  obtain ⟨U, hU, h⟩ := h
  have gt : ∀ᶠ σ in (U : Filter ℝ), 1 < σ := hU self_mem_nhdsWithin
  have mn : ∀ φ c, Bd φ → HasDirichletMean₂ φ c → M φ = c := fun φ c b m => tendsto_nhds_unique (h φ b) (m.mono_left hU)
  have add : ∀ φ ψ, Bd φ → Bd ψ → M (φ + ψ) = M φ + M ψ := fun φ ψ b b' => by
    refine tendsto_nhds_unique (h _ (bd_add b b')) (((h φ b).add (h ψ b')).congr' (gt.mono fun σ h1 => ?_))
    simp only [mean_eq_tsum_dirichletMeanWeight]
    rw [← mul_add, ← (summable_mul_dirichletMeanWeight b h1).tsum_add (summable_mul_dirichletMeanWeight b' h1)]
    simp only [Pi.add_apply, add_mul]
  have smul : ∀ (a : ℂ) φ, Bd φ → M (a • φ) = a * M φ := fun a φ b => by
    refine tendsto_nhds_unique (h _ (bd_smul a b)) (((h φ b).const_mul a).congr fun σ => ?_)
    rw [mean_eq_tsum_dirichletMeanWeight, mean_eq_tsum_dirichletMeanWeight, mul_left_comm, ← tsum_mul_left (a := a)]
    simp only [mul_assoc, Pi.smul_apply, smul_eq_mul]
  have ae : ∀ φ ψ, Bd φ → φ =ᶠ[cofinite] ψ → M φ = M ψ := fun φ ψ b e => by
    have z : ∀ᶠ v in cofinite, (ψ - φ) v = 0 := e.mono fun v hv => by simp [hv]
    have b' := bd_sub (bounded_congr_cofinite b e) b
    have := add _ _ b b'
    rw [mn _ _ b' (hasDirichletMean_zero_of_eventually_zero z)] at this
    simpa using this.symm
  refine ⟨mn, add, fun ι s a φ b => ?_, fun φ b => ?_, ae, fun φ ψ b b' e => ?_⟩
  · induction s using Finset.induction_on with
    | empty => exact mn _ _ (bd_const 0) (hasDirichletMean_zero_of_eventually_zero (by simp))
    | insert i s hi ih =>
      have b1 := b i (by simp)
      have b2 : ∀ j ∈ s, Bd (φ j) := fun j hj => b j (by simp [hj])
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add _ _ (bd_smul _ b1) (bd_sum _ _ fun j hj => bd_smul _ (b2 j hj)), smul _ _ b1, ih b2]
  · refine tendsto_nhds_unique (h _ (b.imp fun C hC v => by simpa using hC v)) (((continuous_conj.tendsto _).comp (h φ b)).congr fun σ => ?_)
    simp only [Function.comp, mean_eq_tsum_dirichletMeanWeight, map_mul, conj_ofReal, conj_tsum]
  · have e' : φ =ᶠ[cofinite] fun v => if (φ v).re ≤ (ψ v).re then φ v else ψ v := e.mono fun v hv => by simp [hv]
    have b1 := bounded_congr_cofinite b e'
    rw [ae _ _ b e']
    refine le_of_tendsto_of_tendsto ((continuous_re.tendsto _).comp (h _ b1)) ((continuous_re.tendsto _).comp (h _ b')) (gt.mono fun σ hσ => ?_)
    simp only [Function.comp]
    rw [(re_mean_eq_tsum b1 hσ).2, (re_mean_eq_tsum b' hσ).2]
    refine mul_le_mul_of_nonneg_left ((re_mean_eq_tsum b1 hσ).1.tsum_le_tsum (fun v => ?_) (re_mean_eq_tsum b' hσ).1) (by linarith)
    refine mul_le_mul_of_nonneg_right ?_ (dirichletMeanWeight_nonneg σ v)
    split_ifs with hv
    exacts [hv, le_rfl]

end Lim

theorem s_lim : St_lim := by
  intro k _ _
  refine ⟨?_, fun _ => Lim.api, fun φ c b h => (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_⟩
  · exact (Lim.along _ (Ultrafilter.of_le (𝓝[>] (1 : ℝ)))).imp fun M hM => ⟨_, Ultrafilter.of_le _, hM⟩
  · obtain ⟨M, hM⟩ := Lim.along (k := k) U hU
    exact h M ⟨U, hU, hM⟩ ▸ hM φ b

end GeneralLinearForms.Descent
