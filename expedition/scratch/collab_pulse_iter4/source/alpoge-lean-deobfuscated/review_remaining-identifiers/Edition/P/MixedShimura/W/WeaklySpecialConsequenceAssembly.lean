/- Reading edition
Combines complex structure equivariance, weakly special chart data and the weakly special
lattice statement to derive a further statement about families of points, whose precise
content is defined elsewhere.
-/

import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework
import P.MixedShimura.A.AnalyticPropagationOfMembership

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology Set

theorem consequence_of_chart_and_lattice_inputs (h4 : ComplexStructureEquivariance) (hChartDecomp : WeaklySpecialChartStatement) (hBetaInput2 : WeaklySpecialLatticeStatement) : AnalyticCoveringStatement := by
  intro g r κ _ D β 𝒳 hD hClosed hβ hc hX hXProp hGerm
  obtain ⟨w, hw, hg⟩ := hGerm
  have hm : ∀ u ∈ D, β u ∈ siegelBlockMatrices g r := fun u hu => hXProp ⟨u, hu, rfl⟩
  have hClosedIn : ∀ X ∈ 𝒳, ∀ y ∈ siegelBlockMatrices g r, y ∈ closure X → y ∈ X := by
    intro X hXm y hy hyc
    obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
    exact (hBetaInput2 g r 𝔩 T hN).2.2.1 y hy hyc
  have hBetaCont : ∀ x ∈ D, ContinuousAt β x := fun x hx =>
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hβ i j x hx).continuousAt
  have hBetaCont2 : ContinuousOn β D := fun x hx => (hBetaCont x hx).continuousWithinAt
  obtain ⟨X, hXm, V, hVo, hVn, hVSub, hVProp⟩ := AnalyticPropagation.exists_open_in_countable_union hD hBetaCont2 hm hc hClosedIn hw hg
  refine ⟨X, hXm, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
  refine AnalyticPropagation.mapsTo_of_open_and_closed hD hClosed.isPreconnected hVo hVn hVSub hVProp ?_ u hu
  intro w' hw' hacc
  have hbw : β w' ∈ lieLocus 𝔩 T := by
    refine hClosedIn _ hXm (β w') (hm w' hw') ?_
    have k := mem_closure_image (hBetaCont w' hw') hacc
    refine closure_mono ?_ k
    rintro _ ⟨u', hu', rfl⟩
    exact hu'.self_of_nhds
  obtain ⟨-, hBetaSpec6, -⟩ := hBetaInput2 g r 𝔩 T hN
  obtain ⟨hN', hws, -⟩ := hBetaSpec6 (β w') hbw
  obtain ⟨D', Φ, Ξ, hC⟩ := hChartDecomp g r 𝔩 (β w') hN'
  have hImage : lieLocus 𝔩 T = Φ '' D' := by rw [← hws, hC.op.2.2.2.2]
  rw [hImage] at hacc ⊢
  have hDetNe : (periodBasisMatrix (β w')).det ≠ 0 := (h4 g r (β w') (hm w' hw')).1
  exact AnalyticPropagation.eventually_mem_image_of_closure hD hβ (periodBasisMatrix (β w')) hDetNe hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind
    (fun c hc => by
      obtain ⟨k, hkProp, hkSpec⟩ := hC.rat c hc
      exact ⟨k, hkProp, hkSpec⟩) hw' hC.op.2.2.2.1 hacc

end MixedShimura2
