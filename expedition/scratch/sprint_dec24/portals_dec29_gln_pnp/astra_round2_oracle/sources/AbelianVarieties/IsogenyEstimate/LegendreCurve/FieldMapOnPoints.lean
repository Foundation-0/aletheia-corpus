import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.PointMapAdditive

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.C

open WeierstrassCurve.Affine IsogenyEstimate.C.LegendreFrameCoordinates

theorem legendre_fieldMap_injective_addHom : IsogenyEstimate.C.C1a := by
  intro Om Om' _ _ _ _ _ φ l
  have hW : (Leg l).toAffine.map φ = (Leg (φ l)).toAffine := by
    ext <;> simp [Leg, a2]
  have ns : ∀ x y : Om, (Leg l).toAffine.Nonsingular x y →
      (Leg (φ l)).toAffine.Nonsingular (φ x) ((fun _ y => φ y) x y) := by
    intro x y h
    rw [← hW]
    exact ((Leg l).toAffine.map_nonsingular φ.injective x y).2 h
  have hneg : ∀ x y : Om, (fun _ y => φ y) x ((Leg l).toAffine.negY x y) =
      (Leg (φ l)).toAffine.negY (φ x) ((fun _ y => φ y) x y) := by
    intro x y
    rw [← hW]
    exact ((Leg l).toAffine.map_negY φ x y).symm
  have hslope : ∀ x1 x2 y1 y2 : Om, (Leg l).toAffine.Equation x1 y1 →
      (Leg l).toAffine.Equation x2 y2 → ¬(x1 = x2 ∧ y1 = (Leg l).toAffine.negY x2 y2) →
      (Leg (φ l)).toAffine.slope (φ x1) (φ x2) ((fun _ y => φ y) x1 y1) ((fun _ y => φ y) x2 y2) =
        φ ((Leg l).toAffine.slope x1 x2 y1 y2) := by
    intro x1 x2 y1 y2 _ _ _
    rw [← hW]
    exact (Leg l).toAffine.map_slope φ x1 x2 y1 y2
  have haddX : ∀ x1 x2 t : Om, φ ((Leg l).toAffine.addX x1 x2 t) =
      (Leg (φ l)).toAffine.addX (φ x1) (φ x2) (φ t) := by
    intro x1 x2 t
    rw [← hW]
    exact ((Leg l).toAffine.map_addX φ x1 x2 t).symm
  have haddY : ∀ x1 x2 y1 t : Om,
      (fun _ y => φ y) ((Leg l).toAffine.addX x1 x2 t) ((Leg l).toAffine.addY x1 x2 y1 t) =
        (Leg (φ l)).toAffine.addY (φ x1) (φ x2) ((fun _ y => φ y) x1 y1) (φ t) := by
    intro x1 x2 y1 t
    rw [← hW]
    exact ((Leg l).toAffine.map_addY φ x1 y1 x2 t).symm
  have injY : ∀ x : Om, Function.Injective ((fun _ y => φ y) x) := fun _ => φ.injective
  refine ⟨AddMonoidHom.mk' (mapPt φ (fun _ y => φ y) ns)
      (mapPt_add φ (fun _ y => φ y) φ ns hneg φ.injective injY hslope haddX haddY),
    mapPt_injective φ (fun _ y => φ y) ns φ.injective injY, fun x y h => ⟨ns x y h, rfl⟩⟩

end IsogenyEstimate.C
