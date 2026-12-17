/- Reading edition
Proves the basic laws for imported models, namely smoothness, homogeneity of the ideal,
stability under raising the degree, and invariance under linear changes and base change.
-/

import P.Varieties.I.IntegralOrbitIngredientList
import P.Varieties.I.ImportedModelStructuralLemmas

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties2.W

theorem base_model_laws_hold : DirectionsIncluded → SmoothHypersurfaces2.Vojta.ArithmeticComputability2 → SmoothnessLaws := by
  intro o _ N n A _ I
  refine ⟨fun d a b h => ⟨⟨h.integral, ?_⟩, ChartIdealSaturation.hom h.cut, fun D hD => ⟨ChartIdealSaturation.up hD h.cut, h.integral, h.canonical⟩⟩,
    fun h => ⟨fun g => ⟨fun k _ φ => ChartIdealSaturation.prime_saturation_move o.subst o.move g φ (h.integral k φ), ?_⟩, fun B _ ψ => ⟨fun k _ φ => ?_, ?_⟩,
      fun _ => ?_⟩⟩
  · obtain ⟨e, γ, h1⟩ := h.canonical
    exact ChartIdealSaturation.exists_frame_of_canonical h1
  · obtain ⟨e, γ, h1, -⟩ := (o.hEquationTransfer N n 0 0 A I g).1 0 _ (ChartIdealSaturation.canonical_of_frames h.smooth)
    exact ChartIdealSaturation.exists_frame_of_canonical h1
  · rw [ChartIdealSaturation.map_map_comp3]
    exact h.integral k _
  · exact ChartIdealSaturation.exists_frame_of_canonical (TangentIdeal.isCanonical_map ψ I _ (ChartIdealSaturation.canonical_of_frames h.smooth))
  · obtain ⟨L, _, ψ, x, hx⟩ := ChartIdealSaturation.exists_point_of_prime_fibers (I := I) fun k _ φ => (h.integral k φ).imp fun P hP => ⟨hP.1, hP.2.1⟩
    obtain ⟨w, hw, -⟩ := h.smooth L ψ x hx.1 hx.2
    exact ChartIdealSaturation.le hw

end ProjectiveVarieties2.W
