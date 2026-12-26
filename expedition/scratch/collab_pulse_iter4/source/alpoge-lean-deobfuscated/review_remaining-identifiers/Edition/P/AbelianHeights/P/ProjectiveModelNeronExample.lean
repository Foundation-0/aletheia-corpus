/- Reading edition
Proves projective models of good reduction Weierstrass curves have the extension property,
products preserve it, and assembles an example giving Néron models over all extensions.
-/

import P.AbelianHeights.A.AbelianVarietyProducts
import P.AbelianHeights.G.GoodReductionBaseChange
import P.AbelianHeights.E.EverywhereGoodReductionExample
import P.AbelianHeights.E.EllipticAbelianVariety
import P.AbelianHeights.S.SmoothWeierstrassIntegralModel
import P.AbelianHeights.E.EllipticCurveAbelianVariety
import P.AbelianHeights.C.ChartMorphismFromPolynomials
import P.AbelianHeights.S.SmoothExtensionPropertyCharts
import P.AbelianHeights.N.NeronModelExistenceStatement

noncomputable section
namespace ArithmeticCore.AbelianHeights2.LocalStructure4
open CategoryTheory Limits AlgebraicGeometry NumberField Neron2 Dual Semistable2 AbelianVarietyArithmetic Hypotheses Torsion5 MvPolynomial PeriodLatticeRealization

theorem projective_model_extends {O : Type} [CommRing O] {a : O} (hΔ : IsUnit (model5 a).Δ)
    (M : ProjectiveChartModel (Ideal.span {(model5 a).polynomial})) : HasDedekindSmoothExtensionProperty M.space.hom := by
  have := M.proper
  refine extends_of_local_lifts _ fun R B _ _ _ _ _ _ z Q hQ gen q _ => ?_
  obtain ⟨r, rfl⟩ := Spec.map_surjective z
  obtain ⟨⟨e, y, h⟩, H⟩ := (chart_morphism_from_polys_holds O _ _ 3 M (EllipticAbelianVariety.weierstrass_polynomial_is_homogeneous _)).1 _ Q
  have hHomEq : ∀ e y, hasChartCoords M Q e y → e = (algebraMap R _).comp r.hom := fun e y h => congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((H e y h).2.2.1.symm.trans (hQ.trans (Spec.map_comp _ _).symm)))
  obtain rfl := hHomEq e y h
  obtain ⟨y₀, eq, -, par⟩ := H _ y h
  obtain ⟨t, m, c, ψ, k, u, one, zero, o, e⟩ := exists_away_chart_lift r.hom hΔ y₀ eq (fun p _ b => by
    obtain ⟨c, g, hg⟩ := gen p b
    obtain ⟨k, w⟩ := M.cover (g (IsLocalRing.closedPoint _))
    obtain ⟨α, hα⟩ := nonempty_lift_int g (M.chart2 k) w
    have h' : hasChartCoords M Q ((c.toRingHom.comp α).comp ((M.chartEval8 k).comp C)) fun i => c (α (M.chartEval8 k (X i))) :=
      ⟨k, 1, c.toRingHom.comp α, by rw [← hg, ← hα, ← Category.assoc, spec_map_comp_spec_map], fun _ => rfl, fun _ =>
          (one_mul _).symm⟩
    rw [hHomEq _ _ h'] at h'
    obtain ⟨t, ht⟩ := (par Q _ h').1 rfl
    exact ⟨c, fun i => α (M.chartEval8 k (X i)), k, t, (congrArg α (M.evalSelf k)).trans (map_one α), ht⟩) q
  obtain ⟨α, rfl⟩ := M.lift k _ ψ one zero
  exact ⟨t, m, c, Spec.map (CommRingCat.ofHom α) ≫ M.chart2 k, (par _ _ ⟨k, 1, c.toRingHom.comp α,
    by rw [← Category.assoc, spec_map_comp_spec_map], o, fun _ => (one_mul _).symm⟩).2 ⟨u, e⟩⟩

theorem abelianProd {K : Type} [Field K] {A B : AbelianVariety2 K} {modelA : ImportedSmoothModel A (𝓞 K)} {modelB : ImportedSmoothModel B (𝓞 K)}
    (hExtA : HasDedekindSmoothExtensionProperty modelA.hom) (pB : HasDedekindSmoothExtensionProperty modelB.hom) : ∃ 𝒩 : ImportedSmoothModel (AbelianVarietyProducts.abelianProd A B) (𝓞 K), HasDedekindSmoothExtensionProperty 𝒩.hom := by
  have := modelA.smooth
  have := modelB.smooth
  have := modelA.separated
  have := modelB.separated
  have := modelA.homQuasiCompact
  have := modelB.homQuasiCompact
  have hSquareA : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = modelA.generic2 ≫ modelA.hom :=
    modelA.isPullback.w.symm
  have hSquareB : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = modelB.generic2 ≫ modelB.hom :=
    modelB.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ modelB.generic2) (pullback.fst A.toOver.hom B.toOver.hom)
      modelB.hom (modelA.generic2 ≫ modelA.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz modelB.isPullback
    rwa [hSquareA] at this
  have top : IsPullback (pullback.map _ _ _ _ modelA.generic2 modelB.generic2 _ hSquareA hSquareB)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst modelA.hom modelB.hom) modelA.generic2 :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ modelA.generic2 modelB.generic2 _ hSquareA hSquareB ≫ pullback.snd modelA.hom modelB.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ modelB.generic2 from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback modelA.hom modelB.hom).flip
  exact ⟨{ left := pullback modelA.hom modelB.hom
           hom := pullback.fst modelA.hom modelB.hom ≫ modelA.hom
           smooth := inferInstance
           separated := inferInstance
           homQuasiCompact := inferInstance
           generic2 := pullback.map _ _ _ _ modelA.generic2 modelB.generic2 _ hSquareA hSquareB
           isPullback := top.paste_vert modelA.isPullback }, hExtA.abelianProd pB⟩

open ExistsGoodReductionAbelianVariety in
theorem neron_models_exist : neronModelsExist := by
  intro g
  have hΔ : IsUnit integralCurve.Δ := by rw [integralCurve_discr]; exact isUnit_one
  obtain ⟨E, c, -, dim, hc, -⟩ := elliptic_curve_is_abelian_variety CubicField28 genericCurve
  obtain ⟨M, j, hMSpec, -, pb, -⟩ := smooth_integral_model_exists_holds CubicField28 integralCurve E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h⟩ : ∃ (A : AbelianVariety2 CubicField28) (𝒩 : ImportedSmoothModel A (𝓞 CubicField28)),
      A.dim = g ∧ HasDedekindSmoothExtensionProperty 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, pointSmoothModel _ _, AbelianVarietyProducts.dim_trivial_abelian, extends_id⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h⟩ := ih
      obtain ⟨productModel, h'⟩ := abelianProd (B := ⟨E.X, E.grp, E.proper, E.integral⟩) (modelB := ⟨M.space.left, M.space.hom, hMSpec,
        inferInstance, inferInstance, j, pb⟩) h (projective_model_extends (a := cbrt28Int) hΔ M)
      exact ⟨_, productModel, (AbelianVarietyProducts.dim_abelianProd _ _).trans (congrArg₂ (· + ·) d dim), h'⟩
  refine ⟨CubicField28, inferInstance, A, d, fun L _ _ a => ?_⟩
  obtain ⟨ψ, hψ⟩ := GoodReductionBaseChange.exists_functionField_compositum a A
  exact ⟨_, ψ, GoodReductionBaseChange.baseChangeSmoothModel a 𝒩, hψ, h.lift_through_pullback (.of_hasPullback 𝒩.hom (Spec.map (CommRingCat.ofHom
    (RingOfIntegers.mapRingHom a)))) (GoodReductionBaseChange.baseChangeSmoothModel a 𝒩).isPullback.w⟩

end ArithmeticCore.AbelianHeights2.LocalStructure4
