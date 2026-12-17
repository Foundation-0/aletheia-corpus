/- Reading edition
Defines finiteness predicates and statements on torsion of group schemes over fields,
including curve dichotomies, Frobenius equations and base change of points. Records
implications reducing semiabelian torsion finiteness and model commutativity to these
ingredients.
-/

import P.AbelianHeights.F.FunctionFieldGaloisCharacters
import P.AbelianHeights.A.AbelianHeightAndReductionStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semiabelian2
open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron2

abbrev spec (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

def specMap2 {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (ψ : R →ₐ[k] S) :
    spec k S ⟶ spec k R := Over.homMk (Spec.map (CommRingCat.ofHom (ψ : R →+* S))) (by
  simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

def specFrobeniusPow (k R : Type) [Field k] [Fintype k] [CommRing R] [Algebra k R] (m : ℕ) : spec k R ⟶ spec k R :=
  specMap2 (FiniteField.frobeniusAlgHom k R ^ m)

def HasFiniteTorsionPoints {k : Type} [CommRing k] (G : GroupScheme2 k) (n : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], {P : spec k Ω ⟶ G.X | P ^ n = 1}.Finite

def IsFiniteTypeQuasiCompact {S : Scheme.{0}} (X : Over S) : Prop := LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

def IsCurveChart {k R : Type} [Field k] [CommRing R] [Algebra k R] (f : R →ₐ[k] algClosureRatFunc k) : Prop :=
  Algebra.FiniteType k R ∧ rationalVariable k ∈ f.range ∧ ∀ y, f y ∈ integralClosureOver (rationalVariable k)

def Tangent2 : Prop := ∀ (k K : Type) [CommRing k] [Field K] [Algebra k K] (G : GroupScheme2 k) (n : ℕ)
  (v : spec k (DualNumber K) ⟶ G.X), (n : K) ≠ 0 → specMap2 (TrivSqZeroExt.fstHom k K K) ≫ v = 1 → v ^ n = 1 → v = 1

def FinitePointsOrExceptionalChart : Prop := ∀ (k : Type) [Field k] (Z : Over (Spec (.of k))), IsFiniteTypeQuasiCompact Z →
  (∀ (Ω : Type) [Field Ω] [Algebra k Ω], Finite (spec k Ω ⟶ Z)) ∨ ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (j : spec k R ⟶ Z) (f : R →ₐ[k] algClosureRatFunc k), IsOpenImmersion j.left ∧ IsCurveChart f

def TorsionFiniteOrCurve : Prop := ∀ (k : Type) [Field k] (G : GroupScheme2 k) (n : ℕ), IsFiniteTypeQuasiCompact G.X → HasFiniteTorsionPoints G n ∨
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (j : spec k R ⟶ G.X) (f : R →ₐ[k] algClosureRatFunc k),
    IsImmersion j.left ∧ j ^ n = 1 ∧ IsCurveChart f

def TorsionFinitenessPrimeToCharacteristic : Prop := ∀ (k : Type) [Field k] (G : GroupScheme2 k) [IsCommMonObj G.X] (n : ℕ), IsFiniteTypeQuasiCompact G.X →
  (n : k) ≠ 0 → HasFiniteTorsionPoints G n

def Lift : Prop := ∀ (k O K : Type) [CommRing k] [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra k O]
  [Algebra k K] [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K] (X : Over (Spec (.of k))), IsProper X.hom →
    Bijective fun P : spec k O ⟶ X => specMap2 (IsScalarTower.toAlgHom k O K) ≫ P

def Coordinates2 : Prop := ∀ (k Ω : Type) [CommRing k] [Field Ω] [Algebra k Ω] (X : Over (Spec (.of k)))
  (P : spec k Ω ⟶ X), LocallyOfFiniteType X.hom → ∃ s : Set Ω, s.Finite ∧
    ∀ σ τ : Ω →ₐ[k] Ω, specMap2 σ ≫ P = specMap2 τ ≫ P ↔ ∀ x ∈ s, σ x = τ x

def DualNumberFrobenius : Prop := ∀ (k : Type) [Field k] [Fintype k] (B : AbelianVariety2 k) (m : ℕ)
  (x : spec k B.functionField2 ⟶ B.toOver), 0 < m → x.left = B.toOver.left.fromSpecStalk (genericPoint _) →
    ∃ j : B.functionField2 →ₐ[k] B.functionField2, specFrobeniusPow k _ m ≫ x = (specMap2 j ≫ x) * x

def Lang2 : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (B : AbelianVariety2 k)
  (m : ℕ) (P : spec k Ω ⟶ B.toOver), 0 < m → ∃ Q, specFrobeniusPow k Ω m ≫ Q = P * Q

def FrobeniusPointReduction : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (B : AbelianVariety2 k)
  (O : ValuationSubring Ω), (∀ c, algebraMap k Ω c ∈ O) → ∃ N : Subgroup (spec k Ω ⟶ B.toOver),
    (∀ (σ τ : Ω →ₐ[k] Ω) Q, AgreeModMaximal O σ τ → (specMap2 σ ≫ Q) / (specMap2 τ ≫ Q) ∈ N) ∧
    ∀ (m : ℕ) c, 0 < m → specFrobeniusPow k Ω m ≫ c = c → (c ∈ N → c = 1) ∧ ∀ (R : Type) [CommRing R] [Algebra k R]
      (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] Ω), IsImmersion j.left → (∀ y, f y ∈ O) → (specMap2 f ≫ j) / c ∈ N →
        ∃ g : R →ₐ[k] Ω, specMap2 g ≫ j = c ∧ ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ O.nonunits

def CharacteristicTorsionFiniteness : Prop := ∀ (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (B : AbelianVariety2 k), HasFiniteTorsionPoints (.mk B.toOver) p

def BaseChangePointsEquiv : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (e : R →+* S) (G : GroupScheme2 R) (Y : Scheme.{0})
  (y : Y ⟶ Spec (.of S)) (y' : Y ⟶ Spec (.of R)), y ≫ Spec.map (CommRingCat.ofHom e) = y' →
    ∃ φ : (Over.mk y ⟶ (baseChange2 e G).X) ≃* (Over.mk y' ⟶ G.X), ∀ P, (φ P).left = P.left ≫ pullback.fst _ _

def TorusTorsion : Prop := ∀ (k : Type) [Field k] (T : GroupScheme2 k) (n : ℕ), IsTorus2 T → n ≠ 0 → HasFiniteTorsionPoints T n

def TorsionFiniteFromOpenSubgroup : Prop := ∀ (k : Type) [Field k] (G₀ G : GroupScheme2 k) [IsCommMonObj G.X] (j : G₀ ⟶ G) (n : ℕ),
  IsFiniteTypeQuasiCompact G.X → IsOpenImmersion j.hom.hom.left → HasFiniteTorsionPoints G₀ n → HasFiniteTorsionPoints G n

def SemiabelianTorsionFinite : Prop := ∀ (k : Type) [Field k] [Finite k] (G : GroupScheme2 k) [IsCommMonObj G.X] (n : ℕ),
  IsFiniteTypeQuasiCompact G.X → HasSemiabelianComponent2 G → n ≠ 0 → HasFiniteTorsionPoints G n

def GenericFiberCommutativity : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : AbelianVariety2 k)
  (𝒩 : ImportedSmoothModel A R) (law : GrpObj (Over.mk 𝒩.hom)), Injective (algebraMap R k) → IsLaw2 𝒩 law →
    IsCommMonObj (Over.mk 𝒩.hom) ∧
      ∀ n : ℕ, 𝒩.generic2 ≫ (𝟙 (Over.mk 𝒩.hom) ^ n).left = (𝟙 A.toOver ^ n).left ≫ 𝒩.generic2

def QuasiFiniteOfFiniteFibers : Prop := ∀ (X Y : Scheme.{0}) (f : X ⟶ Y), LocallyOfFiniteType f →
  (∀ (Ω : Type) [Field Ω] (Q : Spec (.of Ω) ⟶ Y), {P | P ≫ f = Q}.Finite) → LocallyQuasiFinite f

def CurveDichotomyImpliesTorsion : Prop := FinitePointsOrExceptionalChart → TorsionFiniteOrCurve
def CoprimeTorsionReduction : Prop := DualNumberFieldCriterion → Tangent2 → TorsionFiniteOrCurve → TorsionFinitenessPrimeToCharacteristic
def GenericFrobeniusReduction : Prop := DualNumberFieldCriterion → InjectiveOfAlgebraicOverRange → DualNumberFrobenius
def LangReduction : Prop := ValuationRingExtension → Lift → DualNumberFrobenius → Lang2
def FrobeniusReductionFromLift : Prop := Lift → FrobeniusPointReduction
def CharTorsionReduction : Prop :=
  BoundedCharacterImage → FrobeniusTwistedPlaces → TorsionFiniteOrCurve → Coordinates2 → Lang2 → FrobeniusPointReduction → CharacteristicTorsionFiniteness
def TorusTorsionReduction : Prop := BaseChangePointsEquiv → TorusTorsion
def SemiabelianTorsionReduction : Prop := TorsionFinitenessPrimeToCharacteristic → CharacteristicTorsionFiniteness → TorusTorsion → TorsionFiniteFromOpenSubgroup → SemiabelianTorsionFinite
def CommutativityReduction : Prop := BaseChangePointsEquiv → GenericFiberCommutativity
def SemistableBoundReduction : Prop := BaseChangePointsEquiv → TorsionFinitenessPrimeToCharacteristic → SemiabelianTorsionFinite → GenericFiberCommutativity → QuasiFiniteOfFiniteFibers → SemistableOfSemiabelianReduction
def UniqueGroupLawReduction : Prop := BaseChangePointsEquiv → UniqueCompatibleGroupLaw

end ArithmeticCore.AbelianHeights2.Semiabelian2
