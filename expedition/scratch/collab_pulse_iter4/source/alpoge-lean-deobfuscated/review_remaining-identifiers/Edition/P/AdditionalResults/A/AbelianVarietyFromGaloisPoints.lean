/- Reading edition
Constructs a rational identity point and an abelian variety with projective coordinate
cover over a subfield from a Galois-equivariant irreducible projective group embedding
equipped with a multihomogeneous subtraction law.
-/

import P.AdditionalResults.T.TorusAndGaloisProjStructures
import P.AdditionalResults.M.MultihomogeneousLawGaloisDescent
import P.AdditionalResults.C.ComplexTorusEmbeddingProperties
import P.AdditionalResults.P.ProjectiveModelFromConeIdeal
import P.AdditionalResults.L.LocalProjectiveSubtractionCoordinates
import P.AdditionalResults.G.GroupObjectsAndSchemePointEvaluation
import P.AdditionalResults.C.CoeffMapWeightedHomogeneity
import P.AdditionalResults.R.ReducedSchemeMorphismGluing
import P.AdditionalResults.G.GradingFromHomogeneousKernel
import P.AdditionalResults.G.GaloisActionOnAlgebraicIntegers

namespace Torsion5

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AbelianVarietyArithmetic Hypotheses MonoidalCategory CartesianMonoidalCategory
section
variable {k Ω G ι : Type} [Field k] [Field Ω] {e : k →+* Ω} [AddCommGroup G] {x : G → ι → Ω}
  {X : Over (Spec (.of k))} {c : ProjectiveCoordCover X ι} {θ : (spec e ⟶ X) ≃ G} (h₁ : ∀ P, c.FieldInequalityAt P.left (x (θ P)))
include h₁

end

section
variable {k : ComplexSubfield} {G ι : Type} [AddCommGroup G] {x : G → ι → AlgNumbers} {X : Over (Spec (.of k))}
  {c : ProjectiveCoordCover X ι} {θ : (spec (algebraMap k AlgNumbers) ⟶ X) ≃ G} (h₁ : ∀ P, c.FieldInequalityAt P.left (x (θ P)))
include h₁

theorem exists_rational_zero_point (h0 : x 0 ≠ 0)
    (toMatrix3 : ∀ g : absoluteGaloisGroup k, ∃ u : AlgNumbers, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := GaloisActionOnAlgIntegers.twoVarietyResultProof ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := toMatrix3 ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ := ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective c (RingHom.id k) (algebraMap k AlgNumbers) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem GaloisProjVariety.exists_abelian_variety_of_sub_law {k : ComplexSubfield} {G ι : Type} [Finite ι] [AddCommGroup G] [DistribMulAction (absoluteGaloisGroup k) G]
    {x : G → ι → AlgNumbers} (h : GaloisProjVariety k x)
    (law : HasMultihomogeneousRepresentation (RingHom.id AlgNumbers) (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) : ∃ (A : AbelianVariety3 k) (c : ProjectiveCoordCover A.X ι) (θ : GeometricPoint2 A ≃+ G),
      (∀ (g : absoluteGaloisGroup k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.FieldInequalityAt P.schemeHom (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : CoordinateFamily A e, c.FieldInequalityAt P.schemeHom y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k AlgNumbers) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.exists_proper_geometrically_integral_model
  have key : ∀ (P : spec (algebraMap k AlgNumbers) ⟶ X) a, c.FieldInequalityAt P.left (x a) → θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.smul.1 (h₁ P)
    exact h.inj _ _ u hu
  have toMatrix3 : ∀ (g : absoluteGaloisGroup k) a, ∃ u : AlgNumbers, u ≠ 0 ∧ (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := integral_finite_type_product X X
  obtain ⟨_, _⟩ := integral_finite_type_product (X ⊗ X) X
  have hFiniteType : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      HitsLocallyClosed ((·.left) '' (Set.univ : Set (spec (algebraMap k AlgNumbers) ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact alg_closed_points_very_dense _ T
  have hAction := law.exists_factor_of_surjective k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using toMatrix3 g (g⁻¹ • a.1)
    · simpa using toMatrix3 g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := exists_hom_of_points c (hFiniteType (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (exists_local_subtraction_sections h₁ ![fst X X, snd X X] hAction P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := exists_rational_zero_point h₁ (h.ne 0) fun g => by simpa using toMatrix3 g 0
  obtain ⟨grp, hg⟩ := exists_group_object_of_subtraction θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => ext4 (hFiniteType X) fun P _ => e P) fun f g e => ext4 (hFiniteType _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := toMatrix3 g (θ P)
  refine ((h₁ P).map c (g.1 : AlgNumbers →+* AlgNumbers)).smul.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end Torsion5
