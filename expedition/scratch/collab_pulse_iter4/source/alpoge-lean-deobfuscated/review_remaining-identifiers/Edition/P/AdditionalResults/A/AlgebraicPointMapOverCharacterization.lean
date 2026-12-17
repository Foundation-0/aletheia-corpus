/- Reading edition
Rephrases algebraicity of a point map as existence of a morphism in the over category from
the base-changed scheme, compatible with the induced geometric points.
-/

import P.AdditionalResults.S.SixModuleStandaloneBundle
import P.AdditionalResults.S.SpectrumCompositionAndPointStructure
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Hypotheses.PointMorphisms

open AbelianVarietyArithmetic CategoryTheory AlgebraicGeometry Limits MonObj

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : ComplexSubfield}

theorem isAlgebraicPointMap_iff_over {A : AbelianVariety3 K} {B : AbelianVariety3 F} {φ : GeometricPoint2 A →+ GeometricPoint2 B} : IsAlgebraicPointMap φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (specMap2 (algebraMap K AlgNumbers)) ≫ specMap2 (algebraMap F AlgNumbers))
      ⟶ B.X, ∀ (P : GeometricPoint2 A) (s : spec (algebraMap F AlgNumbers) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.schemeHom → s.left ≫ pullback.snd _ _ = 𝟙 _ → (φ P).hom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end Hypotheses.PointMorphisms
