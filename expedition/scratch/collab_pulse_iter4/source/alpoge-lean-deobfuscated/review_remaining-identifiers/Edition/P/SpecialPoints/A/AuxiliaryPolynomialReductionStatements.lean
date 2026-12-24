/- Reading edition
States product-model compatibility conditions and reduction implications showing that
product equation bounds and key vanishing statements yield auxiliary vanishing polynomials
with explicit degree functions.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.U
open PureShimura2 PureShimura2.Datum2 Matrix MvPolynomial
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
open ZilberPink3 (CoordinateRelationDegreeBound)
open Siegel2.F (coordForm)

section
variable {D E : Datum2} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n) {κ : Type}
def shiftedVertexProduct {R : Type} (p : Fin j → Vec2 D.n R) : Vec2 E.n R := fun k => p (e.symm k).1 (e.symm k).2
def PowerOfTwoConstraints : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (shiftedVertexProduct e x) *ᵥ shiftedVertexProduct e y = shiftedVertexProduct e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, shiftedVertexProduct e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = shiftedVertexProduct e fun _ => D.y₀
def signMatrix (θ : Vec2 D.n ℝ → κ → ℂ) (z : Vec2 E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
variable (D) (θ : Vec2 D.n ℝ → κ → ℂ)
abbrev IsIrreducibleClosed (W : Set (Vec2 D.n ℝ)) : Prop := Siegel2.F.Subvariety2 D.X (coordForm θ) W
abbrev complexDimension2 (W : Set (Vec2 D.n ℝ)) : ℕ := Siegel2.F.dim D.X (coordForm θ) W
abbrev logDetDefect (W : Set (Vec2 D.n ℝ)) : ℤ := Siegel2.F.sectionMassDefect D.X (coordForm θ) D.SpecialSet2 W
def VanishingWitness (d : ℕ) (V : Set (Vec2 D.n ℝ)) : Prop := ∃ Θ : MvPolynomial κ ℂ, CoordDual Set.univ d Θ ∧
  (∃ y ∈ V, eval (θ y) Θ ≠ 0) ∧ ∀ W, IsIrreducibleClosed D θ W → W ⊆ V → logDetDefect D θ W < logDetDefect D θ V → ∀ y ∈ W, eval (θ y) Θ = 0
def auxiliaryPolynomialExists2 (f : ℕ → ℕ) : Prop := ∀ d V, IsIrreducibleClosed D θ V → CoordinateRelationDegreeBound θ (complexDimension2 D θ V) d V → VanishingWitness D θ (f d) V
end
def rationalSet : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
def segmentProfile (n d : ℕ) : ℕ := n * (d + 1) ^ (n + 1)
def UniformlyHolds (P : ∀ (D E : Datum2) (j : ℕ) (_ : Fin j × Fin D.n ≃ Fin E.n) (_ : D.ThetaFamilyData), Prop) : Prop :=
  ∀ D E j e C, PowerOfTwoConstraints e → P D E j e C

def auxiliaryStatement2 : Prop := ∀ (D : Datum2) j, ∃ (E : Datum2) (e : Fin j × Fin D.n ≃ Fin E.n), PowerOfTwoConstraints e ∧ ∀ R, isBoundedDatum D R → j ≤ R → isBoundedDatum E (R * R)
def ProductModelCompatibility : Prop := UniformlyHolds fun D E _ e C => (∃ 𝒯, Siegel2.F.ImportedModel E.X (signMatrix e (C.θ 3)) 𝒯) ∧ Siegel2.F.idealDefinedOver (signMatrix e (C.θ 3)) Siegel2.F.AlgNumbers E.X ∧
  (∀ W, LinearGroup.approxClosure E 3 W ↔ Siegel2.F.Closed2 E.X (coordForm (signMatrix e (C.θ 3))) W) ∧
  ∀ p q, shiftedVertexProduct e q ∈ orbitSet (E.level2 3) {shiftedVertexProduct e p} ↔ ∀ i, q i ∈ orbitSet (D.level2 3) {p i}
def DimensionUltraproduct : Prop := UniformlyHolds fun D E j e _ => ∀ U y₀ (p : Fin j → Vec2 D.n ℝ), D.TorsionMatrixCompatibility U y₀ → (∀ i, p i ∈ D.subspaceSlice U y₀) →
  E.sd (shiftedVertexProduct e p) ≤ D.n + ∑ i, Module.finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.partner (p i)) (p i))
def DuplicationModelHeightLowerBound : Prop := UniformlyHolds fun D E j e C => ∀ V (p : Fin j → Vec2 D.n ℝ) (k : ℕ), IsIrreducibleClosed D (C.θ 3) V → (∀ i, p i ∈ V) →
  (∀ U y, D.TorsionMatrixCompatibility U y → V ⊆ orbitSet (D.level2 3) (D.subspaceSlice U y) → k ≤ D.hFinMod U y) →
  (∀ q : Fin j → Vec2 D.n ℝ, (∀ i, q i ∈ V) → shiftedVertexProduct e q ∈ E.pointSpecialClosure (shiftedVertexProduct e p)) → j * k ≤ E.sd (shiftedVertexProduct e p)
def PrimeToPTorsionGeneration : Prop := UniformlyHolds fun D E j e C => ∀ (W : Fin j → Set (Vec2 D.n ℝ)) (K : Subfield ℂ), Countable K → IsAlgClosed K →
  (∀ i, IsIrreducibleClosed D (C.θ 3) (W i)) → ∃ p : Fin j → Vec2 D.n ℝ, (∀ i, p i ∈ W i ∧ W i ⊆ Siegel2.F.pointClosureOver D.X (C.θ 3) K (p i)) ∧
    (∀ q : Fin j → Vec2 D.n ℝ, (∀ i, q i ∈ W i) → shiftedVertexProduct e q ∈ Siegel2.F.pointClosureOver E.X (signMatrix e (C.θ 3)) K (shiftedVertexProduct e p)) ∧
    ∑ i, complexDimension2 D (C.θ 3) (W i) ≤ complexDimension2 E (signMatrix e (C.θ 3)) (Siegel2.F.pointClosureOver E.X (signMatrix e (C.θ 3)) K (shiftedVertexProduct e p))
def ProductEquationBound : Prop := ∀ (κ : Type) [Fintype κ] v d j R, ScaleAtLeast65536 R → Fintype.card κ ≤ R → d ≤ R → j ≤ R →
  ∀ c : Fin (segmentProfile (Fintype.card κ) d + j * v + 2) → Fin j → κ, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ CoordDual rationalSet (A 1 R) P ∧
    ∀ (B : Type) (X : Set B) (θ : B → κ → ℂ) 𝒯 V, Siegel2.F.ImportedModel X θ 𝒯 → Siegel2.F.Subvariety2 X (coordForm θ) V → Siegel2.F.dim X (coordForm θ) V = v →
      CoordinateRelationDegreeBound θ v d V → ∀ p : Fin j → B, (∀ i, p i ∈ V) → eval (fun l => ∏ i, θ (p i) (c l i)) P = 0
def KeyVanishingStatement : Prop := UniformlyHolds fun D E j e C => ∀ μ R V Z, ScaleAtLeast65536 R → C.r 3 ^ j ≤ R → μ + D.n < j → IsIrreducibleClosed D (C.θ 3) V →
  Siegel2.F.Closed2 E.X (coordForm (signMatrix e (C.θ 3))) Z → (∀ q : Fin j → Vec2 D.n ℝ, (∀ i, q i ∈ V) → shiftedVertexProduct e q ∈ Z) →
  (∀ W ⊆ Z, IsIrreducibleClosed E (signMatrix e (C.θ 3)) W → complexDimension2 E (signMatrix e (C.θ 3)) W ≤ μ + j * complexDimension2 D (C.θ 3) V) →
  optimalFamilyBounds E (signMatrix e (C.θ 3)) Set.univ R Z → VanishingWitness D (C.θ 3) (A 1 R) V
def IterationCountBound : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) b f, ScaleAtLeast65536 b → C.r 3 ≤ b → CoordinateRelationDegreeBound (C.θ 3) (complexDimension2 D (C.θ 3) D.X) b D.X → Monotone f →
  (∀ x, A 1 x ≤ f x) → auxiliaryPolynomialExists2 D (C.θ 3) f → ∀ δ V, IsCutOutByHomogeneousEquations D.X (C.θ 3) Set.univ δ V →
    optimalFamilyBounds D (C.θ 3) Set.univ (f^[3 * b + 9] (δ + b) : ℕ) V
def ComponentBoundsTransfer : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) b (c : ℕ → ℕ), ScaleAtLeast65536 b → D.n ≤ b → C.r 3 ≤ b → (∃ k ≤ b, scaleFactor5.ExpansionTermIndex 3 k (C.θ 3)) → Monotone c →
  (∀ δ V, IsCutOutByHomogeneousEquations D.X (C.θ 3) Set.univ δ V → optimalFamilyBounds D (C.θ 3) Set.univ (c δ) V) → ∀ J ∈ periodPoints2 D.L, D.y₀ ∈ hermitianDomain2 D.L J →
  ∀ Γ, Index2 D.L J Γ b → HasComponentBounds D.L J Γ fun δ => A 1 (c (A 1 (δ + b)) + b)
def existsLevelData : Prop := ZilberPink2 → ∀ (D : Datum2) (C : D.ThetaFamilyData), ∃ f, Monotone f ∧ (∀ x, A 1 x ≤ f x) ∧ auxiliaryPolynomialExists2 D (C.θ 3) f
def AuxiliaryPolynomialReduction3 : Prop := auxiliaryStatement2 → ProductModelCompatibility → ProductEquationBound → KeyVanishingStatement → existsLevelData
def OptimalFinitenessFromBounds : Prop := existsLevelData → IterationCountBound → ComponentBoundsTransfer → ZilberPink2 → QualitativeComponentBoundsForm
def UniformAuxiliaryPolynomial : Prop := ∀ F S, withinBounds F S → ∀ D R, isBoundedDatum D R → auxiliaryPolynomialExists2 D ((S.C D).θ 3) fun d => hxPolar F (d + R)
def UniformAuxiliaryReduction : Prop := auxiliaryStatement2 → ProductModelCompatibility → ProductEquationBound → KeyVanishingStatement → torsionLevelFromThreeBounds → optimalBoundsFromCounting → UniformAuxiliaryPolynomial
def uniformFromCore : Prop := UniformAuxiliaryPolynomial → IterationCountBound → ComponentBoundsTransfer → ∀ F S, withinBounds F S → AckermannComponentBoundsForm

end PureShimuraBounds2.U
