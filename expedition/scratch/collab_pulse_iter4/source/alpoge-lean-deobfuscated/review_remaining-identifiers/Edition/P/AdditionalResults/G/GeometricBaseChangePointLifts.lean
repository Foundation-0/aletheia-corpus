/- Reading edition
Defines the integral base change to the algebraic numbers, constructs lifts of points to
the pullback, and verifies both projection identities.
-/

import P.AdditionalResults.T.TorusAndGaloisProjStructures
import P.AdditionalResults.M.MultihomogeneousLawGaloisDescent
import P.AdditionalResults.C.ComplexTorusEmbeddingProperties
import P.AdditionalResults.S.SpectrumCompositionAndPointStructure

namespace Hypotheses.GeometricBaseChange

open AbelianVarietyArithmetic CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F}

noncomputable abbrev baseChangedScheme (A : AbelianVariety3 K) : Scheme.{0} :=
  pullback A.X.hom (specMap2 (algebraMap K AlgNumbers))

instance : IsIntegral (baseChangedScheme A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def pointOfHom (x : spec a ⟶ A.X) : CoordinateFamily A a := Additive.ofMul x

theorem id_comp_algebra_map (K : ComplexSubfield) : (RingHom.id AlgNumbers).comp (algebraMap K AlgNumbers) = algebraMap K AlgNumbers := rfl

noncomputable def pointToPullback (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a) (P : CoordinateFamily A a) :
    Spec (.of Ω) ⟶ baseChangedScheme A :=
  pullback.lift P.schemeHom (specMap2 e) (by rw [PointMorphisms.point_comp_structure_map, PointMorphisms.specMap_comp, ha])

@[reassoc] theorem point_lift_fst (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a) (P : CoordinateFamily A a) :
    pointToPullback e ha P ≫ pullback.fst _ _ = P.schemeHom := pullback.lift_fst _ _ _

@[reassoc] theorem point_lift_snd (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a) (P : CoordinateFamily A a) :
    pointToPullback e ha P ≫ pullback.snd _ _ = specMap2 e := pullback.lift_snd _ _ _

theorem specMap_id2 (R : Type) [CommRing R] : specMap2 (RingHom.id R) = 𝟙 _ := by simp [specMap2]

variable {φ φ' : GeometricPoint2 A →+ GeometricPoint2 B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgNumbers))

noncomputable def overHomOfComp {e : AlgNumbers →+* Ω} (ha : e.comp (algebraMap K AlgNumbers) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMap2 e) :
    spec a ⟶ Over.mk (t ≫ specMap2 (algebraMap K AlgNumbers)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = specMap2 a
    rw [reassoc_of% hs, PointMorphisms.specMap_comp, ha])

end Add

end Hypotheses.GeometricBaseChange
