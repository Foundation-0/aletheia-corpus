/- Reading edition
Defines abelian varieties, their points and Galois actions, formulates uniformization and
torsion properties, and proves that finite sets of geometric points have finite fixing
data.
-/

import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.PicardGroup
import P.ExplicitBounds.A.AlgebraicClosureFixersAndPadicInertia

section

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry MonObj

structure AbelianVariety4 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AbelianVariety4.grp AbelianVariety4.proper AbelianVariety4.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : AbelianVariety4 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev AbelianVariety4.PointOver (A : AbelianVariety4 F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def AffineCompatible {A : AbelianVariety4 F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.PointOver i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def _root_.ArithBounds.Embedding6.transfer15 {k M : AlgebraicIntermediateField} (h : k ≤ M) :
    absoluteFixingGroup M →* absoluteFixingGroup k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end ArithBounds.AbelianVariety2

end

namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry MonObj Limits MonoidalCategory CartesianMonoidalCategory

theorem geometrically_integral_of_dominant {F : Type} [Field F] {X Y : Scheme}
    (u : X ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsSchemeTheoreticallyDominant u] [QuasiCompact u] [GeometricallyIntegral (u ≫ s)] :
    GeometricallyIntegral s := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsIntegral (pullback u a) := GeometricallyIntegral.geometrically_isIntegral y _ _
    ((IsPullback.of_hasPullback u a).paste_vert h)
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.snd u a)
  have h1 := ((IrreducibleSpace.isIrreducible_univ _).image _
    (pullback.snd u a).continuous.continuousOn).closure
  rw [Set.image_univ, (pullback.snd u a).denseRange.closure_eq] at h1
  have : IrreducibleSpace Z := { isPreirreducible_univ := h1.2, toNonempty := ⟨h1.1.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end ArithBounds.AbelianVariety2

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def _root_.ArithBounds.Embedding6.isFrobeniusLift (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def AbelianVariety4.InertiaFixesTorsion2 (A : AbelianVariety4 F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) :
    Prop :=
  ∀ ψ ∈ pointwiseFixingSubgroup (Set.range i), Embedding6.isFrobeniusLift e 1 ψ → ∀ P : A.PointOver i, P ^ N = 1 →
    AffineCompatible ψ P P

end

def EventualPrimeToPTorsionUnramified : Prop :=
  ∀ (M : AlgebraicIntermediateField) [NumberField M] (A : AbelianVariety4 M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : RationalAlgebraicClosure →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p →
      A.InertiaFixesTorsion2 (algebraMap M RationalAlgebraicClosure) e N

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : AbelianVariety4 F} {i : F →+* Ω}

noncomputable def specOverAut (ψ : pointwiseFixingSubgroup (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def pointAutAction (A : AbelianVariety4 F) (ψ : pointwiseFixingSubgroup (Set.range i)) :
    A.PointOver i →* A.PointOver i where
  toFun P := specOverAut ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem affine_compatible_iff_point_action (ψ : pointwiseFixingSubgroup (Set.range i)) {P Q : A.PointOver i} :
    AffineCompatible ψ.1 P Q ↔ pointAutAction A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

end ArithBounds.AbelianVariety2

end

end

section

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMap3 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev specOver3 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMap3 i)

noncomputable def specOverMap {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    specOver3 i' ⟶ specOver3 i :=
  Over.homMk (specMap3 ψ) (by
    simp only [Over.mk_hom, specMap3, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def Points2 (A : AbelianVariety4 F) (i : F →+* R) : Type := Additive (specOver3 i ⟶ A.X)

open MonObj in
noncomputable instance (A : AbelianVariety4 F) (i : F →+* R) : AddCommGroup (Points2 A i) :=
  inferInstanceAs (AddCommGroup (Additive (specOver3 i ⟶ A.X)))

def Points2.toOverHom {A : AbelianVariety4 F} {i : F →+* R} (P : Points2 A i) :
    specOver3 i ⟶ A.X := Additive.toMul P

noncomputable def Points2.toSchemeHom {A : AbelianVariety4 F} {i : F →+* R} (P : Points2 A i) :
    Spec (.of R) ⟶ A.X.left :=
  P.toOverHom.left

theorem Points2.ext {A : AbelianVariety4 F} {i : F →+* R} {P Q : Points2 A i}
    (h : P.toSchemeHom = Q.toSchemeHom) : P = Q :=
  Over.OverMorphism.ext (f := P.toOverHom) (g := Q.toOverHom) h

noncomputable def Points2.mapPoints (A : AbelianVariety4 F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : Points2 A i →+ Points2 A i' where
  toFun P := Additive.ofMul (specOverMap ψ h ≫ P.toOverHom)
  map_zero' := MonObj.comp_one (specOverMap ψ h)
  map_add' P Q := MonObj.comp_mul (specOverMap ψ h) P.toOverHom Q.toOverHom

noncomputable def dimension2 (A : AbelianVariety4 F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : AlgebraicIntermediateField}

abbrev AlgebraicPoints2 (A : AbelianVariety4 K) : Type := Points2 A (algebraMap K RationalAlgebraicClosure)

theorem fixing_aut_comp_algebraMap (g : absoluteFixingGroup K) :
    (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure).comp (algebraMap K RationalAlgebraicClosure) = algebraMap K RationalAlgebraicClosure :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : AbelianVariety4 K) : DistribMulAction (absoluteFixingGroup K) (AlgebraicPoints2 A) where
  smul g P := Points2.mapPoints A (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) (fixing_aut_comp_algebraMap g) P
  one_smul P := by
    apply Points2.ext
    show specMap3 (RingHom.id RationalAlgebraicClosure) ≫ P.toSchemeHom = _
    simp [specMap3]
  mul_smul g h P := by
    apply Points2.ext
    show specMap3 ((g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure).comp (h.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure)) ≫
      P.toSchemeHom =
      specMap3 (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) ≫ specMap3
        (h.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) ≫ P.toSchemeHom
    simp [specMap3]
  smul_zero g := map_zero (Points2.mapPoints A _ (fixing_aut_comp_algebraMap g))
  smul_add g := map_add (Points2.mapPoints A _ (fixing_aut_comp_algebraMap g))

abbrev IndexSet (K : AlgebraicIntermediateField) := HeightOneSpectrum (𝓞 K)

structure PadicEmbeddingAbove (w : IndexSet K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : RationalAlgebraicClosure →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : RationalAlgebraicClosure)‖ < 1

attribute [instance] PadicEmbeddingAbove.prime

def PlaceDividesInt (w : IndexSet K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def residueCard (w : IndexSet K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def IsInertiaElement2 (w : IndexSet K) (g : absoluteFixingGroup K) : Prop :=
  ∃ E : PadicEmbeddingAbove w, IsResiduePowerAction E.e 1 g.1

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open scoped Polynomial
variable {K F : AlgebraicIntermediateField}
section NormalizedUniformization

open Classical in
noncomputable def evalSection2 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IsNormalizedComplexUniformization {X : AbelianVariety4 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ Points2 X σ) : Prop where
  surj : Function.Surjective u
  hTranslate6 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => evalSection2 (u z).toSchemeHom V s)
      {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).toSchemeHom ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => evalSection2 (u z).toSchemeHom U (t i)) (ContinuousLinearMap.id ℂ
    (I → ℂ)) 0

end NormalizedUniformization

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry Limits MonObj

theorem specMap_comp4 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : specMap3 g ≫ specMap3 f = specMap3 (g.comp f) := by
  simp only [specMap3, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem point_comp_structure_map2 {A : AbelianVariety4 K} {i : K →+* R} (P : Points2 A i) :
    P.toSchemeHom ≫ A.X.hom = specMap3 i :=
  Over.w P.toOverHom

end

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : AlgebraicIntermediateField}

structure UniformizationChart (X : AbelianVariety4 K) where
  U : X.X.left.Opens
  t : Fin (dimension2 X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (dimension2 X) → ℂ) →+ Points2 X σ, IsNormalizedComplexUniformization t u

def UniformizationChartExists : Prop := ∀ (K : AlgebraicIntermediateField) (X : AbelianVariety4 K), Nonempty (UniformizationChart X)

def UniformizationKernelIsLattice : Prop :=
  ∀ (K : AlgebraicIntermediateField) (X : AbelianVariety4 K) (U : X.X.left.Opens) (t : Fin (dimension2 X) →
    Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (dimension2 X) → ℂ) →+ Points2 X σ), IsNormalizedComplexUniformization t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (dimension2 X) → ℂ)) = ⊤

def TorsionCardinalityFormula : Prop :=
  ∀ (K : AlgebraicIntermediateField) (X : AbelianVariety4 K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ),
    n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := Points2 X i) n).ker = n ^ (2 * dimension2 X)

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField IsDedekindDomain

def GeometricDivisionAndTorsion : Prop :=
  ∀ (K : AlgebraicIntermediateField) (A : AbelianVariety4 K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := AlgebraicPoints2 A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := AlgebraicPoints2 A) n).ker = n ^ (2 * dimension2 A)

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : AlgebraicIntermediateField}

theorem exists_finite_fixer_of_point {A : AbelianVariety4 K} (P : AlgebraicPoints2 A) :
    ∃ S : Finset RationalAlgebraicClosure, ∀ g : absoluteFixingGroup K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of RationalAlgebraicClosure)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.toSchemeHom x))
  have hr : Set.range P.toSchemeHom ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.toSchemeHom hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.toSchemeHom := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K RationalAlgebraicClosure) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact point_comp_structure_map2 P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => Points2.ext ?_⟩
  show specMap3 (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) ≫ P.toSchemeHom = _
  rw [← e, ← Category.assoc, specMap3, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y :=
      congrArg (fun f : CommRingCat.of K ⟶ .of RationalAlgebraicClosure => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end ArithBounds.AbelianVariety2

end

namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry Matrix
variable {f f' : ℂ → ℂ → ℂ}
section

theorem section_value_comp_complex_specMap {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (specMap3 σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, evalSection2 (specMap3 σ ≫ x) U s = σ (evalSection2 x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : specMap3 σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (specMap3 σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [evalSection2, evalSection2, dite_eq_left h', dite_eq_left h,
    ← Scheme.Hom.appLE_comp_appLE (specMap3 σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end

end ArithBounds.AbelianVariety2

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField
variable {K : AlgebraicIntermediateField}

theorem finite_geometric_torsion2 (h : GeometricDivisionAndTorsion) (X : AbelianVariety4 K) {n : ℕ}
    (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := AlgebraicPoints2 X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem exists_finite_fixer_of_finite_set {X : AbelianVariety4 K} {s : Set (AlgebraicPoints2 X)} (hs : s.Finite) :
    ∃ S : Finset RationalAlgebraicClosure, ∀ g : absoluteFixingGroup K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : AlgebraicPoints2 X => exists_finite_fixer_of_point P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField
variable {K : AlgebraicIntermediateField}

abbrev PadicEmbeddingAbove.IsInertialAt {w : IndexSet K} (E : PadicEmbeddingAbove w) (g : absoluteFixingGroup K) : Prop :=
  IsResiduePowerAction E.e 1 g.1

end ArithBounds.AbelianVariety2

end

end
