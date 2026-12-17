/- Reading edition
Handles casts of affine points between equal Weierstrass curves and base change of
Legendre curves, then shows a torsion point whose Galois conjugates lie in its multiples
generates a stable cyclic subgroup.
-/

import Mathlib
import P.AdditionalResults.L.LegendreIsogenyGaloisInterfaces
import P.AdditionalResults.B.BivariateDescentToAlgebraicNumbers
import P.AdditionalResults.C.ComplexFieldAutomorphisms
import P.AdditionalResults.L.LegendreTorsionCoordinateAlgebraicity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.PolynomialBounds10

open WeierstrassCurve.Affine

noncomputable section

theorem exists_point_transport_of_eq (hWLe3 hPowDiv2 : WeierstrassCurve.Affine ℂ) (e : hWLe3 = hPowDiv2) :
    ∃ m : hWLe3.Point →+ hPowDiv2.Point, Function.Injective m ∧
      ∀ (x y : ℂ) (h : hWLe3.Nonsingular x y), ∃ h' : hPowDiv2.Nonsingular x y,
        m (.some x y h) = .some x y h' := by
  subst e
  exact ⟨AddMonoidHom.id _, Function.injective_id, fun x y h => ⟨h, rfl⟩⟩

theorem cast_some_point (a b : ℂ) (e : a = b) (x y : ℂ) (h : (CyclicIsogenyBounds.legendreCurveAt a).toAffine.Nonsingular x y) :
    ∃ h' : (CyclicIsogenyBounds.legendreCurveAt b).toAffine.Nonsingular x y,
      cast (congrArg (fun m : ℂ => (CyclicIsogenyBounds.legendreCurveAt m).toAffine.Point) e) (Point.some x y h) =
        Point.some x y h' := by
  subst e
  exact ⟨h, rfl⟩

theorem baseChange_legendre_eq (F : IntermediateField ℚ ℂ) (l : F) :
    ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄ℂ) = (CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).toAffine := by
  ext <;> simp [CyclicIsogenyBounds.legendreCurveAt, CyclicIsogenyBounds.legendreA2Coeff, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem exists_algebraic_closure_preimage (F : IntermediateField ℚ ℂ) (ι : AlgebraicClosure F →ₐ[F] ℂ) (z : ℂ)
    (hz : IsAlgebraic F z) : ∃ z0 : AlgebraicClosure F, ι z0 = z := by
  have hi : IsIntegral F z := hz.isIntegral
  set f := (minpoly F z).map (algebraMap F (AlgebraicClosure F)) with hf
  have hs : f.Splits := IsAlgClosed.splits f
  have hFNeZero : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hr : (f.map (ι : AlgebraicClosure F →+* ℂ)).IsRoot z := by
    rw [hf, Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F z
  obtain ⟨z0, hZ0Eq⟩ := hs.mem_range_of_isRoot hFNeZero hr
  exact ⟨z0, hZ0Eq⟩

theorem point_congr {W : WeierstrassCurve.Affine ℂ} {x y x' y' : ℂ} (hx : x = x') (hy : y = y')
    (h : W.Nonsingular x y) : ∃ h' : W.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

theorem stable_cyclic_of_galois_orbit : ModularUnlikelyIntersections.G.HodgeDecomposition := by
  intro F hF l _ _ T N hN hT hstab
  classical
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hE := baseChange_legendre_eq F l
  obtain ⟨curveData, hApprox20, hCurveSpec⟩ := exists_point_transport_of_eq _ _ hE
  let m : CyclicIsogenyBounds.CoordinateFamily (CyclicIsogenyBounds.legendreCurveAt l) →+ (CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).toAffine.Point :=
    curveData.comp (Point.map (W' := (CyclicIsogenyBounds.legendreCurveAt l).toAffine) ι)
  have hmi : Function.Injective m := hApprox20.comp (Point.map_injective _)
  have hms : ∀ (x0 hyPos : AlgebraicClosure F)
      (h : ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 hyPos),
      ∃ h', m (.some x0 hyPos h) = .some (ι x0) (ι hyPos) h' := by
    intro x0 hyPos h
    obtain ⟨h', e⟩ := hCurveSpec _ _ ((WeierstrassCurve.Affine.baseChange_nonsingular
      (W := (CyclicIsogenyBounds.legendreCurveAt l).toAffine) ι.injective x0 hyPos).mpr h)
    exact ⟨h', by
      show curveData (Point.map ι (.some x0 hyPos h)) = _
      rw [Point.map_some]
      exact e⟩
  rcases T with _ | ⟨x, y, hxy⟩
  · change addOrderOf (0 : (CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).toAffine.Point) = N at hT
    rw [addOrderOf_zero] at hT
    subst hT
    refine ⟨0, addOrderOf_zero, fun σ => ?_⟩
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  · have hl' : IsAlgebraic ℚ (l : ℂ) :=
      IsAlgebraic.algHom F.val (Algebra.IsAlgebraic.isAlgebraic l)
    have hOrderNeZero : addOrderOf (Point.some x y hxy : (CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).toAffine.Point) ≠ 0 := by
      rw [hT]; omega
    obtain ⟨hx, hy⟩ := CyclicIsogenyBounds.PeriodMethod.legendre_torsion_coords_algebraic (l : ℂ) hl' x y hxy hOrderNeZero
    obtain ⟨x0, rfl⟩ := exists_algebraic_closure_preimage F ι x (hx.extendScalars (algebraMap ℚ F).injective)
    obtain ⟨hyPos, rfl⟩ := exists_algebraic_closure_preimage F ι y (hy.extendScalars (algebraMap ℚ F).injective)
    have h0 : ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 hyPos :=
      (WeierstrassCurve.Affine.baseChange_nonsingular (W := (CyclicIsogenyBounds.legendreCurveAt l).toAffine)
        ι.injective x0 hyPos).mp (hE ▸ hxy)
    obtain ⟨hIotaNonsingular, hm0⟩ := hms x0 hyPos h0
    have hMapPoint : m (.some x0 hyPos h0) = .some (ι x0) (ι hyPos) hxy := hm0
    refine ⟨.some x0 hyPos h0, ?_, fun σ => ?_⟩
    · rw [← addOrderOf_injective m hmi, hMapPoint, hT]
    · obtain ⟨τ, hτ⟩ := ModularUnlikelyIntersections.C.embeddings_extend_holds F (AlgebraicClosure F) ι (ι.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))
      have hF' : ∀ z ∈ F, (τ : ℂ →+* ℂ) z = z := fun z hz => by
        have := τ.commutes ⟨z, hz⟩
        simpa using this
      have hs := hstab (τ : ℂ →+* ℂ) hF'
      obtain ⟨h1, e1⟩ := ModularUnlikelyIntersections.G.pointConj_some (τ : ℂ →+* ℂ) (l : ℂ) (ι x0) (ι hyPos) hxy
      obtain ⟨h2, e2⟩ := cast_some_point _ _ (hF' (l : ℂ) l.2) _ _ h1
      have hx' : (τ : ℂ →+* ℂ) (ι x0) = ι (σ x0) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g x0) hτ
        simpa using this
      have hy' : (τ : ℂ →+* ℂ) (ι hyPos) = ι (σ hyPos) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g hyPos) hτ
        simpa using this
      obtain ⟨h3, hCoordRelation⟩ := point_congr hx' hy' h2
      have hg0 : ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄(AlgebraicClosure F)).Nonsingular (σ x0) (σ hyPos) :=
        (WeierstrassCurve.Affine.baseChange_nonsingular (W := (CyclicIsogenyBounds.legendreCurveAt l).toAffine)
          (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).injective x0 hyPos).mpr h0
      have hMapSome : CyclicIsogenyBounds.galoisPointMap (CyclicIsogenyBounds.legendreCurveAt l) σ (.some x0 hyPos h0) = .some (σ x0) (σ hyPos) hg0 := rfl
      obtain ⟨h4, hMapSigmaPoint⟩ := hms (σ x0) (σ hyPos) hg0
      have hMapGaloisPoint : m (CyclicIsogenyBounds.galoisPointMap (CyclicIsogenyBounds.legendreCurveAt l) σ (.some x0 hyPos h0)) =
          ModularUnlikelyIntersections.G.pointConjFixed (τ : ℂ →+* ℂ) (l : ℂ) (hF' (l : ℂ) l.2) (.some (ι x0) (ι hyPos) hxy) := by
        rw [hMapSome, hMapSigmaPoint]
        unfold ModularUnlikelyIntersections.G.pointConjFixed
        rw [e1, e2, hCoordRelation]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨k, hmi ?_⟩
      rw [map_zsmul, hMapPoint, hk, ← hMapGaloisPoint]

end

end ModularUnlikelyIntersections.G.PolynomialBounds10

namespace ModularUnlikelyIntersections.G

theorem stable_cyclic_statement_holds : ModularUnlikelyIntersections.G.HodgeDecomposition := ModularUnlikelyIntersections.G.PolynomialBounds10.stable_cyclic_of_galois_orbit

end ModularUnlikelyIntersections.G
