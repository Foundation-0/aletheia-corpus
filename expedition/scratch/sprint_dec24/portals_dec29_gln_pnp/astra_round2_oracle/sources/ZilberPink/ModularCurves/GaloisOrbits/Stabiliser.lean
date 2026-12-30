import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import ZilberPink.ModularCurves.GeneralField.Statements
import ZilberPink.ModularCurves.GeneralField.EmbeddingExtension
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part02

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.StabiliserLargeOrbit

open WeierstrassCurve.Affine

noncomputable section

theorem transport (W1 W2 : WeierstrassCurve.Affine ℂ) (e : W1 = W2) :
    ∃ m : W1.Point →+ W2.Point, Function.Injective m ∧
      ∀ (x y : ℂ) (h : W1.Nonsingular x y), ∃ h' : W2.Nonsingular x y,
        m (.some x y h) = .some x y h' := by
  subst e
  exact ⟨AddMonoidHom.id _, Function.injective_id, fun x y h => ⟨h, rfl⟩⟩

theorem cast_some (a b : ℂ) (e : a = b) (x y : ℂ) (h : (IsogenyEstimate.Leg a).toAffine.Nonsingular x y) :
    ∃ h' : (IsogenyEstimate.Leg b).toAffine.Nonsingular x y,
      cast (congrArg (fun m : ℂ => (IsogenyEstimate.Leg m).toAffine.Point) e) (Point.some x y h) =
        Point.some x y h' := by
  subst e
  exact ⟨h, rfl⟩

theorem legendre_baseChange (F : IntermediateField ℚ ℂ) (l : F) :
    ((IsogenyEstimate.Leg l).toAffine⁄ℂ) = (IsogenyEstimate.Leg (l : ℂ)).toAffine := by
  ext <;> simp [IsogenyEstimate.Leg, IsogenyEstimate.a2, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem mem_range (F : IntermediateField ℚ ℂ) (ι : AlgebraicClosure F →ₐ[F] ℂ) (z : ℂ)
    (hz : IsAlgebraic F z) : ∃ z0 : AlgebraicClosure F, ι z0 = z := by
  have hi : IsIntegral F z := hz.isIntegral
  set f := (minpoly F z).map (algebraMap F (AlgebraicClosure F)) with hf
  have hs : f.Splits := IsAlgClosed.splits f
  have hf0 : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hr : (f.map (ι : AlgebraicClosure F →+* ℂ)).IsRoot z := by
    rw [hf, Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F z
  obtain ⟨z0, hz0⟩ := hs.mem_range_of_isRoot hf0 hr
  exact ⟨z0, hz0⟩

theorem some_congr {W : WeierstrassCurve.Affine ℂ} {x y x' y' : ℂ} (hx : x = x') (hy : y = y')
    (h : W.Nonsingular x y) : ∃ h' : W.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

theorem g2_main : ZilberPinkModularCurves.G.G2 := by
  intro F hF l _ _ T N hN hT hstab
  classical
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hE := legendre_baseChange F l
  obtain ⟨m2, hm2i, hm2s⟩ := transport _ _ hE
  let m : IsogenyEstimate.Pt (IsogenyEstimate.Leg l) →+ (IsogenyEstimate.Leg (l : ℂ)).toAffine.Point :=
    m2.comp (Point.map (W' := (IsogenyEstimate.Leg l).toAffine) ι)
  have hmi : Function.Injective m := hm2i.comp (Point.map_injective _)
  have hms : ∀ (x0 y0 : AlgebraicClosure F)
      (h : ((IsogenyEstimate.Leg l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 y0),
      ∃ h', m (.some x0 y0 h) = .some (ι x0) (ι y0) h' := by
    intro x0 y0 h
    obtain ⟨h', e⟩ := hm2s _ _ ((WeierstrassCurve.Affine.baseChange_nonsingular
      (W := (IsogenyEstimate.Leg l).toAffine) ι.injective x0 y0).mpr h)
    exact ⟨h', by
      show m2 (Point.map ι (.some x0 y0 h)) = _
      rw [Point.map_some]
      exact e⟩
  rcases T with _ | ⟨x, y, hxy⟩
  · change addOrderOf (0 : (IsogenyEstimate.Leg (l : ℂ)).toAffine.Point) = N at hT
    rw [addOrderOf_zero] at hT
    subst hT
    refine ⟨0, addOrderOf_zero, fun σ => ?_⟩
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  · have hl' : IsAlgebraic ℚ (l : ℂ) :=
      IsAlgebraic.algHom F.val (Algebra.IsAlgebraic.isAlgebraic l)
    have hord : addOrderOf (Point.some x y hxy : (IsogenyEstimate.Leg (l : ℂ)).toAffine.Point) ≠ 0 := by
      rw [hT]; omega
    obtain ⟨hx, hy⟩ := IsogenyEstimate.TranscendenceArgument.U4c_holds (l : ℂ) hl' x y hxy hord
    obtain ⟨x0, rfl⟩ := mem_range F ι x (hx.extendScalars (algebraMap ℚ F).injective)
    obtain ⟨y0, rfl⟩ := mem_range F ι y (hy.extendScalars (algebraMap ℚ F).injective)
    have h0 : ((IsogenyEstimate.Leg l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 y0 :=
      (WeierstrassCurve.Affine.baseChange_nonsingular (W := (IsogenyEstimate.Leg l).toAffine)
        ι.injective x0 y0).mp (hE ▸ hxy)
    obtain ⟨h0', hm0⟩ := hms x0 y0 h0
    have hmT : m (.some x0 y0 h0) = .some (ι x0) (ι y0) hxy := hm0
    refine ⟨.some x0 y0 h0, ?_, fun σ => ?_⟩
    · rw [← addOrderOf_injective m hmi, hmT, hT]
    · obtain ⟨τ, hτ⟩ := ZilberPinkModularCurves.C.embeddingExtension_holds F (AlgebraicClosure F) ι (ι.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))
      have hF' : ∀ z ∈ F, (τ : ℂ →+* ℂ) z = z := fun z hz => by
        have := τ.commutes ⟨z, hz⟩
        simpa using this
      have hs := hstab (τ : ℂ →+* ℂ) hF'
      obtain ⟨h1, e1⟩ := ZilberPinkModularCurves.G.legendrePointMap_some₂ (τ : ℂ →+* ℂ) (l : ℂ) (ι x0) (ι y0) hxy
      obtain ⟨h2, e2⟩ := cast_some _ _ (hF' (l : ℂ) l.2) _ _ h1
      have hx' : (τ : ℂ →+* ℂ) (ι x0) = ι (σ x0) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g x0) hτ
        simpa using this
      have hy' : (τ : ℂ →+* ℂ) (ι y0) = ι (σ y0) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g y0) hτ
        simpa using this
      obtain ⟨h3, e3⟩ := some_congr hx' hy' h2
      have hg0 : ((IsogenyEstimate.Leg l).toAffine⁄(AlgebraicClosure F)).Nonsingular (σ x0) (σ y0) :=
        (WeierstrassCurve.Affine.baseChange_nonsingular (W := (IsogenyEstimate.Leg l).toAffine)
          (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).injective x0 y0).mpr h0
      have hgal1 : IsogenyEstimate.gal (IsogenyEstimate.Leg l) σ (.some x0 y0 h0) = .some (σ x0) (σ y0) hg0 := rfl
      obtain ⟨h4, e4⟩ := hms (σ x0) (σ y0) hg0
      have hgal : m (IsogenyEstimate.gal (IsogenyEstimate.Leg l) σ (.some x0 y0 h0)) =
          ZilberPinkModularCurves.G.mapFix (τ : ℂ →+* ℂ) (l : ℂ) (hF' (l : ℂ) l.2) (.some (ι x0) (ι y0) hxy) := by
        rw [hgal1, e4]
        unfold ZilberPinkModularCurves.G.mapFix
        rw [e1, e2, e3]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨k, hmi ?_⟩
      rw [map_zsmul, hmT, hk, ← hgal]

end

end ZilberPinkModularCurves.G.StabiliserLargeOrbit

namespace ZilberPinkModularCurves.G

theorem G2_holds : ZilberPinkModularCurves.G.G2 := ZilberPinkModularCurves.G.StabiliserLargeOrbit.g2_main

end ZilberPinkModularCurves.G
