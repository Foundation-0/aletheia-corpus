/- Reading edition
Derives the tangent statement from complex structure equivariance and weakly special chart
data, using a nonvanishing determinant at the base point to transfer chart information.
-/

import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements
import P.MixedShimura.F.FrameChartLinearization

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology Set

theorem tangent_statement_of_inputs (h4 : ComplexStructureEquivariance) (hDecomp27 : WeaklySpecialChartStatement) : TangentSpaceEquationsStatement := by
  intro g r 𝔩 T₀ hN
  obtain ⟨D', Φ, Ξ, hC⟩ := hDecomp27 g r 𝔩 T₀ hN
  have hDetNeZero : (periodBasisMatrix T₀).det ≠ 0 := (h4 g r T₀ hN.1).1
  have hcol : ∀ a j, periodBasisMatrix T₀ a (Sum.inl j) = Matrix.fromRows T₀ 1 a j := fun a j => by
    simp [periodBasisMatrix, periodGraphInclusion]
  obtain ⟨𝒬, h1, h2⟩ := FrameChartLinearization.exists_polynomial_tangent_cut (periodBasisMatrix T₀) hDetNeZero T₀ hcol hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind hC.hAnalytic2 hC.op.2.2.2.1
    (fun c hc => by
      obtain ⟨k, hRatWitness, hRatSpec⟩ := hC.rat c hc
      exact ⟨k, hRatWitness, hRatSpec⟩)
    (lieTangentSubspace 𝔩 T₀ : Set (CoordinateFamily (g + r))) (fun Δ => by
      have k := (hC.tan 0 hC.op.2.2.1).2 Δ
      rw [hC.op.2.2.2.1] at k
      exact k)
  refine ⟨𝒬, fun P hP T hT => h1 P hP T (by rw [hC.op.2.2.2.2]; exact hT), fun Δ hΔ => h2 Δ hΔ⟩

end MixedShimura2
