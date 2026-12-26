/- Reading edition
States the preliminary hypotheses on profinite integers, lattice realizations, reduction
theory, generator and discriminant bounds, Hodge algebra transport and closure of
compatible representations under sums, conjugation and powers.
-/

import P.AdditionalResults.P.ProfiniteGaloisRepresentationData

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2
open Matrix Module
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 GaloisCompatibleData LaurentPoly)
open Siegel2.ThetaAndLieBounds (ComplexSubfield)
open GrowthBounds (ScaleAtLeast65536)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ProfiniteIntegerLaws : Prop := (∀ x, x ∈ ProfiniteIntegers ↔ ∀ (N N' : ℕ+) (m : ℤ), (N : ℕ) ∣ N' → x N' = m → x N = m) ∧
  (∀ (m : ℤ) (x : ProfiniteIntegers), m ≠ 0 → m • x = 0 → x = 0) ∧ (∀ (n : ℕ+) (x : ProfiniteIntegers), x.1 n = 0 ↔ ∃ y, x = (n : ℕ) • y) ∧
  (∀ (a b : ℤ) (x : ProfiniteIntegers), a • x = b → a ∣ b) ∧ ∀ x : ProfiniteIntegers, (∀ n, IsUnit (x.1 n)) → IsUnit x
def HomSaturationAndIsometricMatchLaws : Prop := ForallSchemePairs fun {Γ ι κ} _ _ _ _ _ L L' => (∀ Δ, IsSaturated2 (Hom L L' Δ)) ∧ IsometricMatch L L ∧
  (IsometricMatch L L' → IsometricMatch L' L ∧ (∀ L₁ : LatticeRepresentationData Γ ι, IsometricMatch L₁ L → IsometricMatch L₁ L') ∧ ∀ χ, ArithmeticCompatibleForms χ L' → ArithmeticCompatibleForms χ L) ∧
  (∀ (L₁ : LatticeRepresentationData Γ ι) (L₁' : LatticeRepresentationData Γ κ), IsometricMatch L₁ L → IsometricMatch L₁' L' → IsometricMatch (L₁.sum2 L₁') (L.sum2 L')) ∧
  ∀ χ E E', IsPolarizationForm2 χ L E → IsPolarizationForm2 χ L' E' → IsPolarizationForm2 χ (L.sum2 L') (fromBlocks E 0 0 E')
def EndomorphismStability : Prop := ForallSchemePairs fun L L' => (IsometricMatch L L' → TorsionMatrixCompatibility L' L' → TorsionMatrixCompatibility L L) ∧
  (TorsionMatrixCompatibility L L → TorsionMatrixCompatibility L L' → TorsionMatrixCompatibility L' L → TorsionMatrixCompatibility L' L' → TorsionMatrixCompatibility (L.sum2 L') (L.sum2 L')) ∧
  ∀ (μ : Type) [Fintype μ] [DecidableEq μ], (TorsionMatrixCompatibility L L → TorsionMatrixCompatibility (L.pow μ) (L.pow μ)) ∧ ∀ χ, ArithmeticCompatibleForms χ L → ArithmeticCompatibleForms χ (L.pow μ)
def IntegralAdjointsAndTraceNondegeneracy : Prop := One fun L => ∀ χ E Δ, IsPolarizationForm2 χ L E → IntegralAdjoints (L.jᵀ * intMatrixCast4 ℝ E) (Hom L L Δ) ∧
  ∀ y ∈ Hom L L Δ, (∀ z ∈ Hom L L Δ, (y * z).trace = 0) → y = 0
def ProjectionIndexBound : Prop := One fun {_ ι} _ _ _ L => ∀ χ N Δ, ArithmeticCompatibleForms χ L → TorsionMatrixCompatibility L L → Proj (Hom L L ⊥) N →
  ∃ m ≤ 4 ^ (card ι * card ι), Proj (Hom L L Δ) (m * N)
def StableSublatticeRealization : Prop := One fun {Γ ι} _ _ _ L => ∀ n H, Stab L n H → ∃ L₁ : LatticeRepresentationData Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤,
  T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧ ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q
def RigidityFromProjectionBound : Prop := One fun L => ∀ Δ X, IsometricProjectionBound L Δ X → LevelFourRigidity L Δ X
def HomLiftingFromSum : Prop := ForallSchemePairs fun L L' => ∀ χ X, ArithmeticCompatibleForms χ L → ArithmeticCompatibleForms χ L' → LevelFourRigidity (L.sum2 L') ⊤ X → HomLiftBound L L' X
def StableProjectionFromSumRigidity : Prop := One fun L => ∀ χ X, ArithmeticCompatibleForms χ L → LevelFourRigidity (L.sum2 L) ⊤ X → PairedBlockConstruction L X
def ConditionalRationalTorsionBound : Prop := One fun L => ∀ c X, L.j * L.j = -1 → LevelFourRigidity (L.sum2 (L.negateAndPrecompose c)) ⊥ X → DiagonalTorsion L c X
def StableSubgroupBoundFromBasisChanges : Prop := One fun {Γ ι} _ _ _ L => ∀ X, (∀ L₁ : LatticeRepresentationData Γ ι, IsometricMatch L₁ L → EquivariantBasisChanges L L₁ ⊤ X) → Sub L X
def CommutantBoundFromPowerSubgroups : Prop := One fun {_ ι} _ _ _ L => ∀ X, Sub (L.pow ι) X → CommutantGeneratedBound L X

def ReductionTheoryExists : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ), Q.PosDef → ∃ (γ : GL ι ℤ) (w : ι → ℝ),
  LaurentPoly (1 / (card ι + 1).factorial) ((intMatrixCast4 ℝ γ.1)ᵀ * Q * intMatrixCast4 ℝ γ.1) w
def ReducedFormGeneratorBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R N : ℕ) (c : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ)
  (U : AddSubgroup (Matrix ι ι ℤ)), ScaleAtLeast65536 R → card ι ≤ R → 0 < c → c⁻¹ ≤ R → LaurentPoly c Q w → IntegralAdjoints Q U → Proj U N →
    Small2 (scale2 12 R N) (U : Set (Matrix ι ι ℤ))
def ReducedPolarizationBasis : Prop := One fun {Γ ι} _ _ _ L => ∀ χ, ArithmeticCompatibleForms χ L → ∃ (γ : GL ι ℤ) (L₁ : LatticeRepresentationData Γ ι) (E : _) (w : _),
  γ.1 ∈ Hom L₁ L ⊤ ∧ γ⁻¹.1 ∈ Hom L L₁ ⊤ ∧ IsPolarizationForm2 χ L₁ E ∧ LaurentPoly (1 / (card ι + 1).factorial) (L₁.jᵀ * intMatrixCast4 ℝ E) w
def SmallHomSetStatement : Prop := ForallSchemePairs fun {_ ι κ} _ _ _ _ _ L L' => ∀ (R N : ℕ) (c : ℝ) χ E E' w w' Δ, ScaleAtLeast65536 R → card ι + card κ ≤ R →
  0 < c → c⁻¹ ≤ R → IsPolarizationForm2 χ L E → IsPolarizationForm2 χ L' E' → LaurentPoly c (L.jᵀ * intMatrixCast4 ℝ E) w → LaurentPoly c (L'.jᵀ * intMatrixCast4 ℝ E') w' →
    Proj (Hom (L.sum2 L') (L.sum2 L') Δ) N → Small2 (scale2 12 R N) (Hom L L' Δ : Set (Matrix κ ι ℤ))
def BoundedScaledLeftInverse : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (R X : ℕ)
  (U : AddSubgroup (Matrix κ ι ℤ)), ScaleAtLeast65536 R → card ι + card κ ≤ R → Small2 X (U : Set (Matrix κ ι ℤ)) →
    (∃ a ∈ U, ∃ δ, HasScaledLeftInverse a δ) → ∃ a ∈ U, ∃ δ ≤ scale2 1 R X, ∃ a' : Matrix ι κ ℤ, 0 < δ ∧ a' * a = δ • 1 ∧
      ∀ i j, |a i j| ≤ scale2 1 R X ∧ |a' j i| ≤ scale2 1 R X
def BasisChangeBoundFromSumProjections : Prop := ForallSchemePairs fun {_ ι κ} _ _ _ _ _ L L' => ∀ R X χ Δ, ScaleAtLeast65536 R → card ι + card κ ≤ R → ArithmeticCompatibleForms χ L → ArithmeticCompatibleForms χ L' →
  IsometricProjectionBound (L.sum2 L') Δ X → EquivariantBasisChanges L L' Δ (scale2 16 R X)
def OrderDiscriminantBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (Q : Matrix ι ι ℝ) (O : Subring (Matrix ι ι ℤ)),
  ScaleAtLeast65536 R → card ι ≤ R → Q.PosDef → IntegralAdjoints Q O.toAddSubgroup → Small2 X (O : Set (Matrix ι ι ℤ)) → Order (scale2 2 R X) O
def EndomorphismOrdersFromProjectionBound : Prop := One fun {_ ι} _ _ _ L => ∀ R X χ Δ, ScaleAtLeast65536 R → card ι ≤ R → ArithmeticCompatibleForms χ L → IsometricProjectionBound L Δ X → EndomorphismOrders L Δ (scale2 16 R X)
def SaturatedSubringAndLieDataCountBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ), ScaleAtLeast65536 R → card ι ≤ R →
  {O : Subring (Matrix ι ι ℤ) | Small2 X (O : Set (Matrix ι ι ℤ)) ∧ IsSaturated2 O.toAddSubgroup}.encard ≤ scale2 1 R X ∧
    {x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ | BoundedLieData X x}.encard ≤ scale2 1 R X
def PeriodMatrixChangeOfBasis : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P : Matrix (Fin g) ι ℂ) j j₁ (γ : GL ι ℤ), IsLatticePeriodMatrix Λ P j →
  intMatrixCast4 ℝ γ.1 * j₁ = j * intMatrixCast4 ℝ γ.1 → IsLatticePeriodMatrix Λ (P * intMatrixCast4 ℂ γ.1) j₁
def NumericalBounds : Prop := (∀ a b c R X Y, ScaleAtLeast65536 R → a < c → b < c → X ≤ scale2 b R Y → scale2 a R X ≤ scale2 c R Y) ∧
  (∀ a R X, ScaleAtLeast65536 R → X ≤ scale2 a R X ∧ scale2 a (GrowthBounds.E 1 R) X = scale2 (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ scale2 1 R X ∧ X ^ n ≤ scale2 1 R X ∧ (GrowthBounds.E 1 R * X * (GrowthBounds.E 1 R * X)) ^ 2 ≤ scale2 2 R X) ∧
  ∀ g, ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → scale2 99 R d ≤ bound g d

def kernelBoundTransfer : Prop := ∀ h R (k : ComplexSubfield) (τ : CoordinateFamily h), Sc h R → FiniteDimensional ℚ k → Over k τ →
  ∃ (γ : Siegel2.SubFamily h) (𝔥 : Siegel2.Lie h), Siegel2.IsReduced3 (1 / Siegel2.N.reduce2 h) (Siegel2.act2 γ.1 τ) ∧ Siegel2.ThetaAndLieBounds.IsCommutingModCentralizer 𝔥 (Siegel2.act2 γ.1 τ) ∧
    ThetaMatrixArithmetic.Small2 (Siegel2.ThetaAndLieBounds.intStep 𝔥) (scale2 16 R (finrank ℚ k))
def BoundedSeminormKernelGenerators : Prop := ∀ h R X (τ : CoordinateFamily h) (U : Submodule ℚ (MatrixFamily h ℚ)), ScaleAtLeast65536 R → 4 * h ≤ R → τ ∈ siegelProof h →
  (∀ z ∈ U, Siegel2.IsInfinitesimallySymplectic z ∧ hcLe2 τ * Siegel2.toR z = Siegel2.toR z * hcLe2 τ) → ThetaMatrixArithmetic.Small2 (U : Set (MatrixFamily h ℚ)) (X : ℕ) →
    ThetaMatrixArithmetic.Small2 {z | z ∈ U ∧ (hcLe2 τ * Siegel2.toR z).trace = 0} (scale2 5 R X)
def MinimalSubspaceSpanBound : Prop := ∀ h R X (τ : CoordinateFamily h) 𝔥, ScaleAtLeast65536 R → 4 * h ≤ R → Siegel2.ThetaAndLieBounds.IsCommutingModCentralizer 𝔥 τ → ThetaMatrixArithmetic.Small2 (Siegel2.ThetaAndLieBounds.intStep 𝔥) (X : ℕ) →
  ThetaMatrixArithmetic.Small2 (Siegel2.ThetaAndLieBounds.intStep (Siegel2.partner τ)) (scale2 9 R X)
def SiegelProjectionStatement : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : CoordinateFamily h) (j : Matrix ι ι ℝ), ScaleAtLeast65536 R → 4 * h ≤ R →
  IsComplexStructureRetract j τ → τ ∈ siegelProof h → (∀ γ : Siegel2.SubFamily h, IsComplexStructureRetract j (Siegel2.act2 γ.1 τ)) ∧ (Core τ X → ∃ N ≤ scale2 4 R X,
    Proj (Hom (.ofComplexStructure j) (.ofComplexStructure j) ⊥) N ∧
      Proj (Hom ((LatticeRepresentationData.ofComplexStructure j).sum2 (.ofComplexStructure (-hcLe2 τ))) ((LatticeRepresentationData.ofComplexStructure j).sum2 (.ofComplexStructure (-hcLe2 τ))) ⊥) N)
def HodgeAlgebraTransport : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (j : Matrix ι ι ℝ)
  (j' : Matrix κ κ ℝ) (a : Matrix κ ι ℤ) (a' : Matrix ι κ ℤ) (δ : ℕ), 0 < δ → a' * a = δ • 1 →
    intMatrixCast4 ℝ a * j = j' * intMatrixCast4 ℝ a → ∀ y, y ∈ lieHullOfMatrix j ↔ ∃ x ∈ lieHullOfMatrix j', y = intMatrixCast4 ℚ a' * x * intMatrixCast4 ℚ a
def FormBoundFromCore : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : CoordinateFamily h) (j : Matrix ι ι ℝ), Sc h R →
  IsComplexStructureRetract j τ → Core τ X → BoundedGeneratorsAndForms j (scale2 24 R X)

def CompatibleSumClosed : Prop := ∀ (k : ComplexSubfield) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : LatticeRepresentationData (FixingAutomorphisms k) ι)
  (L' : LatticeRepresentationData (FixingAutomorphisms k) κ), HasSiegelModel k L → HasSiegelModel k L' → HasSiegelModel k (L.sum2 L')
def CompatibleConjugateClosed : Prop := ∀ (k : ComplexSubfield) (ι : Type) [Fintype ι] [DecidableEq ι] (L : LatticeRepresentationData (FixingAutomorphisms k) ι) c, IsComplexConjugation c → HasSiegelModel k L →
  HasSiegelModel k (L.negateAndPrecompose c)
def CompatiblePowerAndIsogenyClosed : Prop := ∀ (k : ComplexSubfield) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : LatticeRepresentationData (FixingAutomorphisms k) ι),
  (∀ L' : LatticeRepresentationData (FixingAutomorphisms k) κ, IsometricMatch L' L → HasSiegelModel k L → HasSiegelModel k L') ∧ (HasSiegelModel k L → HasSiegelModel k (L.pow κ))
def PeriodSetupExists : Prop := ∀ (k : ComplexSubfield) (ι : Type) [Fintype ι] [DecidableEq ι] (L : LatticeRepresentationData (FixingAutomorphisms k) ι), HasSiegelModel k L →
  ∃ τ : CoordinateFamily (4 * card ι), Over k τ ∧ IsComplexStructureRetract L.j τ
def BoundedCommonFieldWithConjugation : Prop := ∀ k₁ k₂ : ComplexSubfield, FiniteDimensional ℚ k₁ → FiniteDimensional ℚ k₂ → ∃ k : ComplexSubfield, k₁ ≤ k ∧ k₂ ≤ k ∧
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ (finrank ℚ k₁ * finrank ℚ k₂) ^ 2 ∧ ∃ c : FixingAutomorphisms k →* FixingAutomorphisms k, IsComplexConjugation c

def MainPairBoundStatement : Prop := ForallSchemePairs fun {Γ ι κ} _ _ _ _ _ L L' => ∀ (g R : ℕ) (k : ComplexSubfield) (r : FixingAutomorphisms k →* Γ) c χ, card ι ≤ 2 * g →
  card κ ≤ 2 * g → Sc (32 * (g + 1) ^ 2) R → FiniteDimensional ℚ k → IsComplexConjugation c → Good k r χ L → Good k r χ L' →
    TorsionMatrixCompatibility L L' → TorsionMatrixCompatibility L' L → PairBoundConclusions L L' r c (scale2 60 R (finrank ℚ k))

end TorsionPoints2
