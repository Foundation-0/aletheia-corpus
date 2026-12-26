/- Reading edition
Characterizes graph limits of operators on completions as membership in a closed graph
submodule, and solves graph equations orthogonal to finite kernels.
-/

import P.Varieties.H.HodgePackageHarmonicTheory

set_option autoImplicit false
noncomputable section
open Filter Topology Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
open HodgePackage
namespace orthogonalSolvability
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def toCompletionLinear : S →ₗ[ℂ] Completion S := (Completion.toComplₗᵢ (𝕜 := ℂ) (E := S)).toLinearMap
def closedGraph (X : Module.End ℂ S) : Submodule ℂ (Completion S × Completion S) := (LinearMap.range (toCompletionLinear.prod (toCompletionLinear ∘ₗ X))).topologicalClosure
theorem graphLimit_iff_mem_closedGraph {X : Module.End ℂ S} {u a : Completion S} : InClosedGraph X u a ↔ (u, a) ∈ closedGraph X := by
  refine Iff.trans ⟨fun ⟨s, p, q⟩ => ⟨_, fun j => ⟨s j, rfl⟩, p.prodMk_nhds q⟩, fun ⟨y, m, t⟩ => ?_⟩ mem_closure_iff_seq_limit.symm
  choose s e using m
  rw [← funext e] at t
  exact ⟨s, (continuous_fst.tendsto _).comp t, (continuous_snd.tendsto _).comp t⟩

theorem solve {X X' : Module.End ℂ S} (ad : IsAdjointPair2 X X') (sq : X * X = 0) {K : Submodule ℂ (Completion S)} [FiniteDimensional ℂ K]
    (hK : ∀ u, u ∈ K ↔ IsOrthogonalToRange (X + X') u) (st : ∀ u ∈ K, InClosedGraph X u 0) {C : ℝ} (hApproximation : ∀ s : S, ∃ k ∈ K, ‖(s : Completion S) - k‖ ≤ C * ‖(X + X') s‖)
    {a : Completion S} (ha : a ∈ Kᗮ) (pa : IsOrthogonalToRange X' a) : ∃ u ∈ Kᗮ, InClosedGraph X u a := by
  have e : K = (LinearMap.range (toCompletionLinear ∘ₗ (X + X')))ᗮ := Submodule.ext fun u => (hK u).trans ⟨fun h _ ⟨s, e⟩ => e ▸ h s, fun h s => h _ ⟨s, rfl⟩⟩
  obtain ⟨y, m, t⟩ := mem_closure_iff_seq_limit.1 ((Submodule.orthogonal_orthogonal_eq_closure _).le (e ▸ ha))
  choose s hs using m
  have hs : ∀ j, (((X + X') (s j) : S) : Completion S) = y j := hs
  have b : ∀ j, ‖((X' (s j) : S) : Completion S)‖ ≤ ‖y j - a‖ := fun j => by
    have z : ⟪X' (s j), X (s j)⟫_ℂ = 0 := by rw [ad.symm, ← Module.End.mul_apply, sq, LinearMap.zero_apply, inner_zero_right]
    have := norm_inner_le_norm (𝕜 := ℂ) ((X' (s j) : S) : Completion S) (y j - a)
    rw [inner_sub_right, pa, sub_zero, ← hs, Completion.inner_coe, LinearMap.add_apply, inner_add_right, z, zero_add, ← LinearMap.add_apply, hs,
      ← Completion.inner_coe, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at this
    exact (norm_nonneg _).eq_or_lt.elim (fun h => h ▸ norm_nonneg _) (le_of_mul_le_mul_left this)
  have t' : Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 a) := by
    have := t.sub (squeeze_zero_norm b (tendsto_iff_norm_sub_tendsto_zero.1 t))
    rw [sub_zero] at this
    exact this.congr fun j => by rw [← hs, LinearMap.add_apply, Completion.coe_add, add_sub_cancel_right]
  have g : ∀ v : S, ‖Kᗮ.starProjection v‖ ≤ C * ‖(X + X') v‖ := fun v => by
    obtain ⟨k, m, l⟩ := hApproximation v
    have := (Kᗮ.norm_starProjection_apply_le (v - k)).trans l
    rwa [map_sub, (Submodule.starProjection_apply_eq_zero_iff _).2 (K.le_orthogonal_orthogonal m), sub_zero] at this
  have c : CauchySeq fun j => Kᗮ.starProjection (s j) := by
    have := (cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq).const_mul C
    rw [mul_zero] at this
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) this)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← hs, ← hs, ← Completion.coe_sub, ← Completion.coe_sub, Completion.norm_coe, ← map_sub]
    exact g _
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨u, K.isClosed_orthogonal.mem_of_tendsto hu (.of_forall fun j => Kᗮ.starProjection_apply_mem _), graphLimit_iff_mem_closedGraph.2
    ((Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hu.prodMk_nhds t') (.of_forall fun j => ?_))⟩
  have := (closedGraph X).sub_mem (graphLimit_iff_mem_closedGraph.1 ⟨fun _ => s j, tendsto_const_nhds, tendsto_const_nhds⟩)
    (graphLimit_iff_mem_closedGraph.1 (st _ ((K.orthogonal_orthogonal).le (Kᗮ.sub_starProjection_mem_orthogonal (s j : Completion S)))))
  rwa [Prod.mk_sub_mk, sub_sub_cancel, sub_zero] at this

theorem tendsto_coe_completion_zero {X : Module.End ℂ S} {s : ℕ → S} (h : Tendsto (fun j => X (s j)) atTop (𝓝 0)) : Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 0) :=
  ((Completion.continuous_coe S).tendsto' 0 0 Completion.coe_zero).comp h
end orthogonalSolvability
open orthogonalSolvability

theorem graph_closure_solvability : KaehlerIdentities → HarmonicCharacterization → HarmonicFiniteDim → OrthogonalSolvability := by
  intro k st gp S _ _ P p a ha X m
  obtain ⟨hHead, hNext, hThird, -, -, -, -, -, -, -, -, -, -, -, -, -, nm⟩ := k S P p.1
  obtain ⟨h, -⟩ := st S P p
  obtain ⟨_, -, C, g⟩ := gp S P p
  have g' : ∀ s : S, ∃ k ∈ P.harmonicSubspace, ‖(s : Completion S) - k‖ ≤ |C| * 2 * ‖(P.halfDifferentialMinusCommutator + P.dPlusAdjoint) s‖ := fun s => (g s).imp fun k h => ⟨h.1, h.2.trans (by
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self C) (abs_le_of_sq_le_sq' ?_ (by positivity)).2 (norm_nonneg _) (abs_nonneg C)
    rw [(nm s).2.2.2.1]
    nlinarith [sq_nonneg ‖(P.halfDifferentialMinusCommutator + P.dPlusAdjoint) s‖])⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · refine solve (fun u v => ?_) p.1.sq (fun u => (h u).2.2.2) (fun u m => ?_) g ha
    · rw [hThird, hNext, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, hHead.adj, hHead.adjoints]
    · obtain ⟨s, a, b⟩ := (h u).1.1 m
      refine ⟨s, a, tendsto_coe_completion_zero ?_⟩
      simpa only [hNext, LinearMap.add_apply, add_zero] using (b P.delPart (by simp)).add (b P.halfDifferentialMinusCommutator (by simp))
  · exact solve hHead.adjoints hHead.hSquare (fun u => (h u).2.2.1) (fun u m => ((h u).1.1 m).imp fun s a => ⟨a.1, tendsto_coe_completion_zero (a.2 _ (by simp))⟩)
      (fun s => (nm s).2.2.2.2.symm ▸ g' s) ha
  · exact solve hHead.adj hHead.sq (fun u => (h u).2.1) (fun u m => ((h u).1.1 m).imp fun s a => ⟨a.1, tendsto_coe_completion_zero (a.2 _ (by simp))⟩) g' ha
end ProjectiveVarieties2.OperatorModel
