/- Reading edition
Defines points of abelian varieties over rings, their functorial maps and Galois action,
together with finite places, compatible p-adic embeddings and inertia conditions.
-/

import P.AdditionalResults.A.AbelianVarietiesAndGeometricPoints

namespace Hypotheses

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain AbelianVarietyArithmetic
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMap2 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMap2 i)

noncomputable def specOverMap {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (specMap2 ψ) (by
    simp only [Over.mk_hom, specMap2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def CoordinateFamily (A : AbelianVariety3 F) (i : F →+* R) : Type := Additive (spec i ⟶ A.X)

open MonObj in
noncomputable instance (A : AbelianVariety3 F) (i : F →+* R) : AddCommGroup (CoordinateFamily A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec i ⟶ A.X)))

def CoordinateFamily.hom {A : AbelianVariety3 F} {i : F →+* R} (P : CoordinateFamily A i) : spec i ⟶ A.X := Additive.toMul P

noncomputable def CoordinateFamily.schemeHom {A : AbelianVariety3 F} {i : F →+* R} (P : CoordinateFamily A i) : Spec (.of R) ⟶ A.X.left :=
  P.hom.left

theorem CoordinateFamily.ext {A : AbelianVariety3 F} {i : F →+* R} {P Q : CoordinateFamily A i} (h : P.schemeHom = Q.schemeHom) : P = Q :=
  Over.OverMorphism.ext (f := P.hom) (g := Q.hom) h

noncomputable def CoordinateFamily.map (A : AbelianVariety3 F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : CoordinateFamily A i →+ CoordinateFamily A i' where
  toFun P := Additive.ofMul (specOverMap ψ h ≫ P.hom)
  map_zero' := MonObj.comp_one (specOverMap ψ h)
  map_add' P Q := MonObj.comp_mul (specOverMap ψ h) P.hom Q.hom

noncomputable def dim (A : AbelianVariety3 F) : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : ComplexSubfield}

abbrev GeometricPoint2 (A : AbelianVariety3 K) : Type := CoordinateFamily A (algebraMap K AlgNumbers)

theorem galois_comp_algebra_map (g : absoluteGaloisGroup K) : (g.1 : AlgNumbers →+* AlgNumbers).comp (algebraMap K AlgNumbers) = algebraMap K AlgNumbers :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : AbelianVariety3 K) : DistribMulAction (absoluteGaloisGroup K) (GeometricPoint2 A) where
  smul g P := CoordinateFamily.map A (g.1 : AlgNumbers →+* AlgNumbers) (galois_comp_algebra_map g) P
  one_smul P := by
    apply CoordinateFamily.ext
    show specMap2 (RingHom.id AlgNumbers) ≫ P.schemeHom = _
    simp [specMap2]
  mul_smul g h P := by
    apply CoordinateFamily.ext
    show specMap2 ((g.1 : AlgNumbers →+* AlgNumbers).comp (h.1 : AlgNumbers →+* AlgNumbers)) ≫ P.schemeHom =
      specMap2 (g.1 : AlgNumbers →+* AlgNumbers) ≫ specMap2 (h.1 : AlgNumbers →+* AlgNumbers) ≫ P.schemeHom
    simp [specMap2]
  smul_zero g := map_zero (CoordinateFamily.map A _ (galois_comp_algebra_map g))
  smul_add g := map_add (CoordinateFamily.map A _ (galois_comp_algebra_map g))

abbrev FinitePlace6 (K : ComplexSubfield) := HeightOneSpectrum (𝓞 K)

structure CoordinateRankEmbedding (w : FinitePlace6 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : AlgNumbers →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgNumbers)‖ < 1

attribute [instance] CoordinateRankEmbedding.prime

def placeDividesInt (w : FinitePlace6 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def residueFieldCard (w : FinitePlace6 K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def isInertiaAt (w : FinitePlace6 K) (g : absoluteGaloisGroup K) : Prop := ∃ E : CoordinateRankEmbedding w, ActsByResiduePower E.e 1 g.1

variable [NumberField K]
end Hypotheses
