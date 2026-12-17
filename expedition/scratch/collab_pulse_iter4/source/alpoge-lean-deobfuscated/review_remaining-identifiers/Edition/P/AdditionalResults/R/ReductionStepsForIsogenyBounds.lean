/- Reading edition
States reduction steps deriving isogeny and Galois image bounds from torsion duality, a
cyclotomic character with compatible forms, Weil pairing compatibility, integral scalar
endomorphisms, and explicit tower inequalities.
-/

import P.AdditionalResults.U.UniformBoundsForAbelianVarieties
import P.AdditionalResults.A.AnalyticFrameRealizationStatements
import P.AdditionalResults.G.GaloisImageAndPolarizationStatements

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj Module Matrix
open Siegel2.ThetaAndLieBounds (ComplexSubfield)

def IsCyclotomicCharacter3 {K : Ground2} (χ : absoluteGaloisGroup K → ProfiniteIntegers) : Prop :=
  ∀ s (N : ℕ+) (ζ : Algebraic2), ζ ^ (N : ℕ) = 1 → s ζ = ζ ^ ((χ s).1 N).val
abbrev AreDualLevelStructures {K : Ground2} {A B : AbelianVariety2 K} {g g' : ℕ} (Φ : LevelStructure3 A g) (Φ' : LevelStructure3 B g') : Prop :=
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)

def SchemeClassFromZeroBound : Prop := ForAllAbelianVarietyPairs fun {K} _ A _ => ∀ e g (Φ : LevelStructure3 A g) X Y, Real e Φ → (X + 1) ^ (4 * g ^ 2 + 1) ≤ Y →
  (∀ (B : AbelianVariety2 K) (Φ' : LevelStructure3 B B.dim2), B.dim2 = A.dim2 → Real e Φ' → EquivariantBasisChanges Φ.L Φ'.L ⊤ X) → FinitelyManyIsogenyClasses Y A
def IsogenyBoundsFromTorsionDuality : Prop := ForAllAbelianVarietyPairs fun A B => ∀ g g' (Φ : LevelStructure3 A g) (Φ' : LevelStructure3 B g') X, AreDualLevelStructures Φ Φ' →
  (AreDualLevelStructures Φ' Φ → AreDualLevelStructures Φ Φ → HasBoundedInverseDegree Φ.L Φ'.L X → IsogenyHasBoundedInverse X A B) ∧ (GaloisMapsLiftToHom X A B → ExistsIsogenyOfLargeLevel X A B)
def MainImplication9 : Prop := ComplexStructureDeterminedByHull → PeriodStructureAbelianTransfer → PeriodLatticeFiniteness → FinitelyManyCMComplexStructures
def CyclotomicCompatibleForms : Prop := ∀ (K : Ground2) [NumberField K], ∃ χ, IsCyclotomicCharacter3 χ ∧
  ∀ (A : AbelianVariety2 K) e g (Φ : LevelStructure3 A g), Real e Φ → ArithmeticCompatibleForms χ Φ.L
def UniformizationPairingCompatible : Prop := ForAllAbelianVarietyPairs fun {K} _ A _ => ∀ e g (Φ : LevelStructure3 A g) χ E (u : _ →+ Additive (A.RationalPoint2 (e.comp (algebraMap K _)))),
  Real e Φ → IsCyclotomicCharacter3 χ → IsPolarizationForm2 χ Φ.L E → IsAnalyticUniformization2 u → ∃ P, IsLatticePeriodMatrix u.ker P Φ.L.j ∧ ImportedOverGround u P E
def FieldOfDefinitionBound2 : Prop := ForAllAbelianVarietyPairs fun {K} _ A _ => ∀ e g (Φ : LevelStructure3 A g) Δ, Real e Φ → ContainsCongruenceSubgroup Φ.L Δ → ∃ k : ComplexSubfield, FiniteDimensional ℚ k ∧
  finrank ℚ k ≤ finrank ℚ K * Δ.index ∧ ∀ s : absoluteGaloisGroup K, (∀ x, e x ∈ k → s x = x) → s ∈ Δ
def IntegralScalarsOnly : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* Algebraic2) (G : GroupSchemeOver F) (t : TorsionFamily α (PointsOverEmbedding i G))
  U, IsTorsionParametrization t → Dual t t U → IsEndomorphismRing G ℤ → ∀ a ∈ U, ∃ k : ℤ, a = k • 1
def EllipticImageFromCommutatorBound : Prop := ForAllAbelianVarietyPairs fun A _ => ∀ g (Φ : LevelStructure3 A g) M X, g = 1 → 0 < M → M ≤ X → GradingRep Φ.L M → BoundedIndexData Φ.L X → BoundedIndexEllipticImage X A
def TowerBoundArithmetic : Prop := ∀ R X m, GrowthBounds.ScaleAtLeast65536 R → (∀ n ≤ R, (X + 1) ^ (n ^ 2 + 1) ≤ scale2 1 R X) ∧ X * X ^ 4 ≤ scale2 1 R X ∧
  GrowthBounds.E 1 R * X * X ≤ scale2 2 R X ∧ GrowthBounds.E 1 R * X ≤ scale2 2 R X ∧
    scale2 60 R ((GrowthBounds.E 1 R * X * (X * m)) ^ 2) ≤ (GrowthBounds.E 1 R * X * X * m + 2) ^ GrowthBounds.E 61 R

end TorsionPoints2
