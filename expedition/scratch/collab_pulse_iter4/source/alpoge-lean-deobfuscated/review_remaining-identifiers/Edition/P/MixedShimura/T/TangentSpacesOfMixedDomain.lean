/- Reading edition
Identifies the embedded subdomain with the mixed domain and combines stabilizer finiteness
and equivariance to describe tangent spaces of weakly special loci.
-/

import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework
import P.MixedShimura.S.StandardInclusionMatrixIdentities
import P.Siegel.A.AnalyticMatrixCalculus
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.MemSubvarietyIffCoordInSlice
open Matrix Complex Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem embedded_domain_eq : siegelCompressionDomain (firstColumnsEmbedding g r) = siegelBlockMatrices g r := Set.ext fun T => and_congr_right' (by rw [inclusion_sandwich_eq_topLeft])
theorem frame_eq_chart_frame (T : CoordinateFamily (g + r)) : periodBasisMatrix T = chartFrame (firstColumnsEmbedding g r * (firstColumnsEmbedding g r)ᵀ) T :=
  from_cols_eq_chart_frame T _ (fun _ i => by simp) fun _ j => by simp [low]
theorem graph_difference_set_eq_orbit (𝔨 : Lie (g + r)) (T : CoordinateFamily (g + r)) : {T' ∈ siegelCompressionDomain (firstColumnsEmbedding g r) | -I • inducedMap T' - -I • inducedMap T ∈ toFamily2 𝔨} = MixedShimura2.lieLocus 𝔨 T := by
  rw [embedded_domain_eq]
  exact Set.ext fun T' => and_congr_right' (by rw [← smul_sub, Submodule.smul_mem_iff _ (neg_ne_zero.2 I_ne_zero)]; rfl)

theorem tangent_space_assembly (hStabFinite2 : SiegelCoordinateChart) (hSchemeBound2 : ComplexStructureEquivariance) (hPairBound16 : MumfordTateAlgebraStatement) : WeaklySpecialChartStatement := by
  intro g r 𝔩 T h
  have e : ∀ (𝔨 : Lie (g + r)) T, lieTangentSubspace 𝔨 T = (toFamily2 𝔨).map (ev T) := span_action_eq_map_eval
  have m : ∀ 𝔨 : Lie (g + r), MixedShimura2.hFinMod 𝔨 T = Module.finrank ℂ ((toFamily2 𝔨).map (ev T)) := fun 𝔨 =>
    congrArg (fun U : Submodule ℂ (CoordinateFamily (g + r)) => Module.finrank ℂ U) (span_action_eq_map_eval 𝔨 T)
  obtain ⟨D, Φ, Ξ, a, b, c, d, f, s⟩ := chart2 hStabFinite2 inclusion_transpose_mul_self inclusion_conj_eq AnalyticUniformization.place_extension AnalyticUniformization.matrix_inv_det_deriv_holds (H := fun T => -I • inducedMap T)
    (fun T t => by
      have := (hSchemeBound2 g r T (embedded_domain_eq.le t)).1
      rw [← frame_eq_chart_frame]
      exact ⟨this.isUnit, product_relation_of_torsion this⟩) (embedded_domain_eq.ge h.1) (hRelation3 h.2.2) (ev_span_isSymm (fun A a => (h.2.1 A a).1) h.1.1) (m 𝔩)
  rw [graph_difference_set_eq_orbit] at a
  rw [← frame_eq_chart_frame] at d
  refine ⟨D, Φ, Ξ, a, b, c, d, by simpa only [e] using f, fun 𝔨 k => (s _ (hRelation3 k.2.2)).imp fun U u => ?_⟩
  have i := (hPairBound16 g r).1 {𝔩, 𝔨}
  rw [sInf_pair, iInf_pair] at i
  rw [m (𝔩 ⊓ 𝔨), e 𝔨, ← graph_difference_set_eq_orbit 𝔨, show toFamily2 (𝔩 ⊓ 𝔨) = toFamily2 𝔩 ⊓ toFamily2 𝔨 from i]
  exact u

end MixedShimura2.MemSubvarietyIffCoordInSlice
