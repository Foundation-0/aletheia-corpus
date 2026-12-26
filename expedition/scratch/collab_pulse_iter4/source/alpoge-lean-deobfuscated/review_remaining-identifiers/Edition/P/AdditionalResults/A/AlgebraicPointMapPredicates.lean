/- Reading edition
Defines when a homomorphism of geometric points comes from a morphism of base-changed
schemes, and strengthens this by requiring compatibility with the absolute Galois action.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces
import P.AdditionalResults.A.AbelianVarietiesAndGeometricPoints

namespace Hypotheses

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain AbelianVarietyArithmetic
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

end Points

variable {K F : ComplexSubfield}

def IsAlgebraicPointMap {A : AbelianVariety3 K} {B : AbelianVariety3 F} (φ : GeometricPoint2 A →+ GeometricPoint2 B) : Prop :=
  ∃ f : pullback A.X.hom (specMap2 (algebraMap K AlgNumbers)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ specMap2 (algebraMap F AlgNumbers) ∧
    ∀ (P : GeometricPoint2 A) (s : Spec (.of AlgNumbers) ⟶ pullback A.X.hom (specMap2 (algebraMap K AlgNumbers))),
      s ≫ pullback.fst _ _ = P.schemeHom → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).schemeHom = s ≫ f

structure IsGaloisAlgebraicPointMap {A B : AbelianVariety3 K} (φ : GeometricPoint2 A →+ GeometricPoint2 B) : Prop where
  alg : IsAlgebraicPointMap φ
  smul : ∀ (g : absoluteGaloisGroup K) P, φ (g • P) = g • φ P

attribute [instance] CoordinateRankEmbedding.prime

variable [NumberField K]
end Hypotheses
