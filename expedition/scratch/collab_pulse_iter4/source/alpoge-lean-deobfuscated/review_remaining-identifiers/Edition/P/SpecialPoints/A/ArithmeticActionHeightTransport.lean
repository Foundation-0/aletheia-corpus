/- Reading edition
Bounds the Killing determinant and rational denominators by the height level, then
transports bounded fiber translation data through a reduced rational action at the next
level.
-/

import P.SpecialPoints.S.SmallPointActionBoundedness
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
open PureShimura2 PureShimuraBounds2.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ScaleAtLeast65536 Z) {P : MvPolynomial σ ℂ}
theorem nat_abs_killing_det_le {D : Datum2} (s : isBoundedDatum D Z) : (killingMatrix2 D.L ℤ).det.natAbs ≤ A 1 Z := by
  have : BoxRow (hFrame7 s.1) D.L 0 := ⟨s.2.1⟩
  have := ((everyAtom.algebraic_height_properties _ _ (weight_mono4 (K.degreeBlock (K := ℂ) (hFrame7 s.1) 99 (b := (killingMatrix2 D.L ℂ).det) (by decide) ()) (double_ack_level_le_ack_six s.1 99))).2.2.2.2.2.2 (killingMatrix2 D.L ℤ).det
    ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast, Int.abs_eq_natAbs] at this
  exact Int.ofNat_le.1 this
theorem den_dvd_factorial_of_height_bound {q : ℚ} (h : flagWeightsSatisfy Z q) : q.den ∣ Z.factorial :=
  Nat.dvd_factorial q.den_pos ((everyAtom.algebraic_height_properties _ _ (K.P.height_bound_map (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl).1
theorem fiber_translation_bound_after_action (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) {D : Datum2} {α y} (s : isBoundedDatum D Z) (a : D.EquivariantBasisChanges D α) (q : ReducedFourVertexData Z α) (c : fiberTranslationCentralizer D Z y) :
    fiberTranslationCentralizer D (A 1 Z) (W.reindexRat α y) := by
  obtain ⟨-, -, e, b, -⟩ := map_arithmeticAction2 D D _ _ y a (L.compatible_of_admissible (overflow_le_bucket_capacity D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩).2.2.2.2.1)
  exact ⟨((frameworkInput D).2.1 _ (a.2.2.2 y c.1.1)).2 ((congrArg (D.hFinMod · _) b).trans (e.trans (((frameworkInput D).2.1 y c.1.1).1 c.1))),
    Morphism3.modularAction s.1 s.2.1.1 (fun x => K.P.height_bound_map (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
end PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
