/- Reading edition
Constructs proper Néron models in every dimension using elliptic curves and
products. Applies the group law and integrality results to these models.
-/

import P.AbelianHeights.P.ProjectiveModelNeronExample
import P.AbelianHeights.E.EllipticFamilyGoodReduction
import P.AbelianHeights.P.ProperModelIntegrality
import P.Periods.G.GeometricConnectednessOfGroups
import P.AdditionalResults.S.SchemeSectionEvalAndCoords

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semiabelian2
open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory NumberField Neron2 ArithmeticCore.AbelianHeights2.Dual Semistable2 LocalStructure4

theorem weierstrass_abelian_variety_data : EllipticCurveAsAbelianVariety := by
  intro K _ W _
  obtain ⟨A, c, θ, dim, hc, hθ⟩ := elliptic_curve_is_abelian_variety K W
  refine ⟨⟨A.X, A.grp, A.proper, A.integral⟩, fun P x => c.FieldInequalityAt P x, θ, dim, hθ, fun F _ P => ⟨c.exists_coords_of_local_ring P, fun x h =>
    ⟨h.imp fun _ h => h.2.1, fun _ => h.smul c, fun σ => h.map c σ, fun E _ e i w => ⟨?_, fun v hvMem => ?_⟩⟩⟩⟩
  · exact (hc F _ x (h.imp fun _ h => h.2.1)).1 ⟨Additive.ofMul (Over.homMk P w), h⟩
  · subst hvMem
    obtain ⟨Q, -, hQ⟩ := Torsion5.ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective c e i (P := Over.homMk P w) h
    exact ⟨_, hQ⟩

theorem abelian_unit_and_product_data : ProductsOfAbelianVarieties := fun K => ⟨⟨pointAbelianVariety K, AbelianVarietyProducts.dim_trivial_abelian, inferInstanceAs (IsIso (𝟙 _))⟩,
  fun A B => ⟨AbelianVarietyProducts.abelianProd A B, fst _ _, snd _ _, AbelianVarietyProducts.dim_abelianProd A B,
    by rw [lift_fst_snd]; infer_instance, inferInstance, inferInstance⟩⟩

theorem proper_model_connected_fibers_of_iso : ProperModelConnectedFibers := fun _ A _ _ _ _ ⟨φ⟩ =>
  PeriodLatticeRealization.geometrically_connected_of_iso_pullback (A := ⟨A.toOver, A.grp, A.proper, A.integral⟩) φ

theorem proper_models_in_every_dimension (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : AbelianVariety2 K) (𝒩 : ImportedSmoothModel A (𝓞 K)), A.dim = g ∧ 𝒩.IsNeron2 ∧ IsProper 𝒩.hom := by
  open ExistsGoodReductionAbelianVariety in
  have hΔ : IsUnit integralCurve.Δ := by rw [integralCurve_discr]; exact isUnit_one
  open ExistsGoodReductionAbelianVariety in
  obtain ⟨E, c, -, dim, hc, -⟩ := elliptic_curve_is_abelian_variety CubicField28 genericCurve
  obtain ⟨M, j, hMSpec, -, pb, -⟩ := smooth_integral_model_exists_holds _ _ E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h, p⟩ : ∃ (A : AbelianVariety2 ExistsGoodReductionAbelianVariety.CubicField28)
      (𝒩 : ImportedSmoothModel A (𝓞 ExistsGoodReductionAbelianVariety.CubicField28)), A.dim = g ∧ HasDedekindSmoothExtensionProperty 𝒩.hom ∧ IsProper 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, pointSmoothModel _ _, AbelianVarietyProducts.dim_trivial_abelian, extends_id, inferInstanceAs (IsProper (𝟙 _))⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h, p⟩ := ih
      have := 𝒩.smooth
      have s := (IsPullback.of_hasPullback A.toOver.hom E.X.hom).flip.paste_horiz pb
      rw [← 𝒩.isPullback.w] at s
      have top : IsPullback (pullback.lift _ _ ((Category.assoc _ _ _).trans s.w.symm)) (pullback.fst _ _)
          (pullback.fst 𝒩.hom M.space.hom) 𝒩.generic2 := IsPullback.of_right (by rwa [pullback.lift_snd])
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback 𝒩.hom M.space.hom).flip
      have p' : IsProper (pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom) := inferInstance
      exact ⟨AbelianVarietyProducts.abelianProd A ⟨E.X, E.grp, E.proper, E.integral⟩, ⟨_, pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom,
        inferInstance, inferInstance, inferInstance, _, top.paste_vert 𝒩.isPullback⟩,
        (AbelianVarietyProducts.dim_abelianProd _ _).trans (congrArg₂ (· + ·) d dim),
        h.abelianProd (projective_model_extends (a := ExistsGoodReductionAbelianVariety.cbrt28Int) hΔ M), p'⟩
  exact ⟨_, inferInstance, A, 𝒩, d, h.lift_through_pullback (.id_horiz _) 𝒩.isPullback.w, p⟩

theorem models_of_group_law_and_reduction (law : UniqueCompatibleGroupLaw) (red : SmoothModelIntegrality) : SemistableNeronModelsInEveryDimension := fun g =>
  let ⟨K, _, A, 𝒩, d, n, p⟩ := proper_models_in_every_dimension g
  let ⟨l, h, _⟩ := law K _ A 𝒩 n
  ⟨K, inferInstance, A, 𝒩, d, n, (red K A 𝒩 l p h).2⟩

end ArithmeticCore.AbelianHeights2.Semiabelian2
