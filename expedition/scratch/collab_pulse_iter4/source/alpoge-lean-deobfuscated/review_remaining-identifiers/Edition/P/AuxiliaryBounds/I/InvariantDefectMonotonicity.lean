/- Reading edition
Shows that for an integer matrix with nonzero rational determinant, the local map defect
at a prime ℓ is monotone along nested subobjects that the commutant operation fixes.
-/

module
public import P.AuxiliaryBounds.E.EquivariantScalarExtensions
public import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.DefectMonotone
open AuxiliaryTheory

theorem local_defect_mono_of_invariant {A : ArithmeticModel} {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {t : Matrix ι ι ℤ} (ht : (intMatrixCast ℚ t).det ≠ 0) {X Y : A.M.Sub ι} (hXY : X ≤ Y)
    (hX : ArithmeticModel.mapIntMatrix t X = X) (hY : ArithmeticModel.mapIntMatrix t Y = Y) : A.localMapDefect ℓ t X ≤ A.localMapDefect ℓ t Y := by
  have hu : IsUnit (intMatrixCast ℚ t).det := isUnit_iff_ne_zero.mpr ht
  have h1 : intMatrixCast ℚ t * (intMatrixCast ℚ t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : (intMatrixCast ℚ t)⁻¹ * intMatrixCast ℚ t = 1 := Matrix.nonsing_inv_mul _ hu
  have hX' : X.map (intMatrixCast ℚ t) = X := hX
  have hY' : Y.map (intMatrixCast ℚ t) = Y := hY
  have hc : X.comap2 (intMatrixCast ℚ t) = X := by
    have e : X.map (intMatrixCast ℚ t) = X.comap2 (intMatrixCast ℚ t)⁻¹ := SubmoduleModel.Sub.map_eq_comap_of_inverse h1 h2 X
    calc X.comap2 (intMatrixCast ℚ t) = (X.comap2 (intMatrixCast ℚ t)⁻¹).comap2 (intMatrixCast ℚ t) := by rw [← e, hX']
      _ = X.comap2 ((intMatrixCast ℚ t)⁻¹ * intMatrixCast ℚ t) := SubmoduleModel.Sub.comap_comap2 _ _ _
      _ = X := by rw [h2, SubmoduleModel.Sub.comap_one]
  have hb : A.placeImage ℓ X = A.placeImage ℓ Y ⊓ (A.placeImage ℓ X).comap2 t := by
    have h := A.frobeniusLift_comap ℓ t Y X
    rwa [hc, inf_eq_right.mpr hXY] at h
  have hm : (A.placeImage ℓ X).map t = (A.placeImage ℓ Y).map t ⊓ A.placeImage ℓ X := by
    conv_lhs => rw [hb]
    exact SubmoduleModel.Sub.map_inf_comap _ _ _
  unfold ArithmeticModel.localMapDefect
  rw [hX', hY', hm]
  calc (A.pl ℓ).T.rel (A.placeImage ℓ X) ((A.placeImage ℓ Y).map t ⊓ A.placeImage ℓ X)
      = (A.pl ℓ).T.rel (A.placeImage ℓ X) ((A.placeImage ℓ Y).map t) :=
        MeasuredSystem2.rel_eq_of_inf_eq _ (by rw [inf_comm _ (A.placeImage ℓ X), ← inf_assoc, inf_idem])
    _ ≤ (A.pl ℓ).T.rel (A.placeImage ℓ Y) ((A.placeImage ℓ Y).map t) :=
        MeasuredSystem2.rel_mono_left _ ((A.placeImage ℓ).mono hXY) _

end ZeroEstimates.Field.DefectMonotone
