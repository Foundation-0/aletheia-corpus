/- Reading edition
Combines graded space properties with a base extension argument to derive the required
bound for weighted differential data.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.AdditionalResults.I.IntermediateFieldsAndOrbitDegreeBounds
import P.UniformPoints.A.AlgebraicBaseChangeAndDimension
set_option autoImplicit false

namespace UniformPoints2.IntermediateFieldBounds.C
open UniformPoints2.C
theorem graded_bound_of_base_extension (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.C.RemoveCompanionHypothesis := by
  intro n B h k K _ _ _ _ fg σ _ _ z D hCoordForm _ μ l hRatQuot _ cd p hBoundsPull lw
  obtain ⟨F, _, _, _, _, _, _, f1, f2, ge, tb, hTranscBasis⟩ := exists_intermediate_field_preserving_bases Coordinates4.Qbar hRatQuot fg (GT.IntermediateFieldTheory.fg_of_le_of_fg le_top fg)
  obtain ⟨D', hDSpec, -⟩ := (hDualDerivations F K f2 σ z ((tb _ z).1 hCoordForm.tb)).1
  obtain ⟨c, c0, hc⟩ := (weighted_section_properties k K fg σ z D hCoordForm).2.2 F σ z D' hDSpec
  have e : ∀ m g, g * c ^ m ∈ weightedSections D' μ m ↔ g ∈ weightedSections D μ m := fun m g => (((weighted_section_properties F K f2 σ z D' hDSpec).1 μ m).1 _).trans (Iff.trans (forall_congr' fun O =>
    (imp_congr_left (hTranscBasis O).symm).trans (imp_congr_right fun d => forall₂_congr fun π _ => by
      rw [mul_right_comm]
      exact hc O ((hTranscBasis O).1 d) _ _ _)) (((weighted_section_properties k K fg σ z D hCoordForm).1 μ m).1 g).symm)
  have w : ∀ m, Lw D' μ m ↔ Lw D μ m := fun m => and_congr_right fun _ => ⟨fun ⟨y, g, a, b, d⟩ => ⟨y, g / c ^ m, (tb _ y).2 a, div_ne_zero b (pow_ne_zero _ c0), fun x u => (e m _).1 (by
    rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ c0)]
    exact d x u)⟩, fun ⟨y, g, a, b, d⟩ => ⟨y, g * c ^ m, (tb _ y).1 a, mul_ne_zero b (pow_ne_zero _ c0), fun x u => by
      rw [mul_right_comm]
      exact (e m _).2 (d x u)⟩⟩
  exact (h F K f2 σ z D' hDSpec μ l f1 (fun _ => ge) cd p (hBoundsPull.imp fun _ t O d => t O ((hTranscBasis O).2 d)) ((w l).2 lw)).imp fun m a => ⟨a.1, (w m).1 a.2⟩
end UniformPoints2.IntermediateFieldBounds.C
