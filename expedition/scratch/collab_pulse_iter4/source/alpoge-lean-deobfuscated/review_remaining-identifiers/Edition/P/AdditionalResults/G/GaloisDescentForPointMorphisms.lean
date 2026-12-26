/- Reading edition
Proves base change to algebraic numbers is reduced, and that a Galois-equivariant
algebraic map of geometric points descends to a morphism of underlying schemes over the
base field.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.E.ExponentialTransferProof
import P.AdditionalResults.B.BaseChangeMorphismTransport
import P.AdditionalResults.B.BaseChangeAndAlgebraicMatrices
import P.AdditionalResults.F.FiniteGaloisRestrictionAndPowers
import P.AdditionalResults.G.GeometricBaseChangePointLifts

namespace Hypotheses

open AbelianVarietyArithmetic CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace CommutantGeneratedBound

variable {K : ComplexSubfield}

theorem isReduced_tensor_algebraicNumbers (L : Type) [Field L] [Algebra K L] : IsReduced (TensorProduct K L AlgNumbers) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (specMap2 (algebraMap K AlgNumbers)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := isReduced_tensor_algebraicNumbers (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L AlgNumbers).hom

instance : Flat (specMap2 (algebraMap K AlgNumbers)) := inferInstance

instance : Surjective (specMap2 (algebraMap K AlgNumbers)) := inferInstance

theorem exists_complex_aut_of_embeddings {Ω : Type} [Field Ω] {e e' : AlgNumbers →+* Ω}
    (h : e.comp (algebraMap K AlgNumbers) = e'.comp (algebraMap K AlgNumbers)) :
    ∃ g : absoluteGaloisGroup K, e.comp (g.1 : AlgNumbers →+* AlgNumbers) = e' := by
  let _ : Algebra AlgNumbers Ω := e.toAlgebra
  let φ : AlgNumbers →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' AlgNumbers).toRingEquiv, fun z hz => (φ.restrictNormal' AlgNumbers).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes AlgNumbers x⟩

variable {A B : AbelianVariety3 K} {φ : GeometricPoint2 A →+ GeometricPoint2 B}

theorem galoisTwist_comp_morphism_eq (h : IsGaloisAlgebraicPointMap φ) (g : absoluteGaloisGroup K) : GeometricBaseChange.slotDegree A g ≫ GeometricBaseChange.pointMapMorphism h.alg = GeometricBaseChange.pointMapMorphism h.alg :=
  GeometricBaseChange.ext_of_points ((GeometricBaseChange.galoisTwist_morphism_comp_structure h.alg rfl).trans (GeometricBaseChange.morphism_comp_structure h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, GeometricBaseChange.galoisTwist_comp_morphism_point h.alg rfl, GeometricBaseChange.basePoint_comp_morphism, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem comp_alg_eq_of_fst_eq (h : IsGaloisAlgebraicPointMap φ) {Ω : Type} [Field Ω] {a b : Spec (.of Ω) ⟶ GeometricBaseChange.baseChangedScheme A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a ≫ GeometricBaseChange.pointMapMorphism h.alg = b ≫ GeometricBaseChange.pointMapMorphism h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change specMap2 e₁ = _ at h₁
  change specMap2 e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := exists_complex_aut_of_embeddings (K := K) (e := e₁) (e' := e₂) (by
    have : specMap2 (e₁.comp (algebraMap K AlgNumbers)) = specMap2 (e₂.comp (algebraMap K AlgNumbers)) := by
      rw [← PointMorphisms.specMap_comp, ← PointMorphisms.specMap_comp, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ GeometricBaseChange.slotDegree A g := pullback.hom_ext
    (by rw [GeometricBaseChange.slotDegree, Category.assoc, pullback.lift_fst, e])
    (by rw [GeometricBaseChange.slotDegree, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      PointMorphisms.specMap_comp])
  rw [this, Category.assoc, galoisTwist_comp_morphism_eq h]

theorem ext4 {u v : A.X ⟶ B.X} (h : ∀ P : GeometricPoint2 A, P.hom ≫ u = P.hom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (specMap2 (algebraMap K AlgNumbers)))]
  refine GeometricBaseChange.ext_of_points (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [GeometricBaseChange.point_lift_fst_assoc, GeometricBaseChange.point_lift_fst_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem exists_model_morphism_of_galois_algebraic (h : IsGaloisAlgebraicPointMap φ) : ∃ f : A.X ⟶ B.X, ∀ P, (φ P).hom = P.hom ≫ f := by
  let p := pullback.fst A.X.hom (specMap2 (algebraMap K AlgNumbers))
  have : IsLocallyNoetherian (GeometricBaseChange.baseChangedScheme A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom (specMap2 (algebraMap K AlgNumbers)))
  have k : pullback.fst p p ≫ GeometricBaseChange.pointMapMorphism h.alg = pullback.snd p p ≫ GeometricBaseChange.pointMapMorphism h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact comp_alg_eq_of_fst_eq h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, GeometricBaseChange.morphism_comp_structure, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (GeometricBaseChange.pointMapMorphism h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = GeometricBaseChange.pointMapMorphism h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by rw [← cancel_epi p, reassoc_of% hf, GeometricBaseChange.morphism_comp_structure, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).schemeHom = P.schemeHom ≫ f
  rw [← GeometricBaseChange.basePoint_comp_morphism h.alg, ← hf, GeometricBaseChange.point_lift_fst_assoc]

end CommutantGeneratedBound

end Hypotheses
