/- Reading edition
Establishes contravariant composition of spectrum maps and identifies the composite of a
point morphism with the variety’s structure morphism.
-/

import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Hypotheses.PointMorphisms

open AbelianVarietyArithmetic CategoryTheory AlgebraicGeometry Limits MonObj

theorem specMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : specMap2 g ≫ specMap2 f = specMap2 (g.comp f) := by
  simp only [specMap2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem point_comp_structure_map {A : AbelianVariety3 K} {i : K →+* R} (P : CoordinateFamily A i) : P.schemeHom ≫ A.X.hom = specMap2 i :=
  Over.w P.hom

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : ComplexSubfield}
end Hypotheses.PointMorphisms
