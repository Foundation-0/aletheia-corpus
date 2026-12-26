/- Reading edition
Defines abelian varieties as proper geometrically integral group schemes, their point
groups over ring maps, the Galois action on algebraic points, inertia at primes and good
reduction via torsion fixed by inertia.
-/

import Mathlib

namespace AbelianVarietyGalois

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Height
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def Invariant2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev AlgNumbers := AlgebraicClosure ℚ

abbrev ComplexSubfield := IntermediateField ℚ AlgNumbers

noncomputable abbrev absoluteGaloisGroup (k : ComplexSubfield) := Invariant2 (k : Set AlgNumbers)

def ActsByResiduePower {p : ℕ} [Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure AbelianVariety3 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AbelianVariety3.grp AbelianVariety3.proper AbelianVariety3.integral

section RingMaps
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMap2 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMap2 i)

noncomputable def specOverMap {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (specMap2 ψ) (by
    simp only [Over.mk_hom, specMap2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end RingMaps

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : AbelianVariety3 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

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

variable {K : ComplexSubfield}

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

def isInertiaAt (w : FinitePlace6 K) (g : absoluteGaloisGroup K) : Prop := ∃ E : CoordinateRankEmbedding w, ActsByResiduePower E.e 1 g.1

def fixesCoprimeTorsion (A : AbelianVariety3 K) (w : FinitePlace6 K) (g : absoluteGaloisGroup K) : Prop :=
  ∀ (n : ℕ) (P : GeometricPoint2 A), ¬ placeDividesInt w n → n • P = 0 → g • P = P

def GoodReduction3 (A : AbelianVariety3 K) (w : FinitePlace6 K) : Prop := ∀ g, isInertiaAt w g → fixesCoprimeTorsion A w g

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IsNormalizedExponential {F : ComplexSubfield} {X : AbelianVariety3 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ CoordinateFamily X σ) : Prop where
  surj : Function.Surjective u
  holomorphic : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).schemeHom ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).schemeHom V s) {z | ⊤ ≤ (u z).schemeHom ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).schemeHom ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).schemeHom U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

end AbelianVarietyGalois
