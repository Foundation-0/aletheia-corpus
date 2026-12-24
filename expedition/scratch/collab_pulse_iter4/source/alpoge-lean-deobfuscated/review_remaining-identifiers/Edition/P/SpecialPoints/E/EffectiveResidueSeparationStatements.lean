/- Reading edition
Defines quantitative statements about bounded algebraic relations, specialization,
valuation separation and prime families, together with implications linking these
statements.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.PureShimura.Z.ZilberPinkReductionStatementsPart2
import P.PureShimura.B.BoundedIntegralAlgebraicNumbers
import P.AdditionalResults.I.IteratedExponentialTowerCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveResidueSeparation
open Matrix Complex MvPolynomial PureShimura2 PureShimura2.H PureShimura2.Datum2 NumberField
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval HasPermutationExpansion IsBoundedMonic)
open Siegel2.uniformHeightOrSubspace (IsInertiaOnAlgebraic)
open Siegel2.F (embed2)
open GrowthBounds (E)
open PureShimura2.H.HeightBoundedAlgebraics (ControlAssignment)

def Condition {σ L : Type} [Field L] (T : σ → L) (a : L) (X : ℕ) : Prop := ∃ p, IsBoundedMonic p X ∧ p.eval₂ (intPolyEval T) a = 0
def iteratedExponentialAckBound : Prop := ∀ j R, ScaleAtLeast65536 R → R + 2 * j ≤ E 1 R → E j R ≤ A 3 R
def scaledIntegralityTransitivity : Prop := ∀ (σ τ L : Type) [Fintype σ] [Fintype τ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (w : τ → L) a (X ν : ℕ),
  ScaleAtLeast65536 X → Fintype.card τ ≤ X → 0 < ν → ν ≤ X → (∀ i, Condition T (ν * w i) X) → Condition w a X → Condition T (ν ^ Siegel2.FrobeniusProjectiveFiltration.Height3.scaledRootBound X * a) (E 1 X)
def GaloisEquivThetaRatios : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (X : ℕ), ScaleAtLeast65536 X →
  (∀ (q : Polynomial (MvPolynomial σ ℤ)) a, q.natDegree ≤ X → (∀ k, HasPermutationExpansion (q.coeff k) X (2 ^ X)) → q.eval₂ (intPolyEval T) a = 0 →
    Condition T (intPolyEval T q.leadingCoeff * a) (E 1 X)) ∧
  ∀ s : Finset L, s.card ≤ X → (∀ a ∈ s, Condition T a X) → (∃ p, IsBoundedMonic p (E 1 X) ∧ ∀ a ∈ s, p.eval₂ (intPolyEval T) a = 0) ∧
    ∃ F, F ≠ 0 ∧ HasPermutationExpansion F (E 1 X) (2 ^ E 1 X) ∧ ∀ a ∈ s, Condition T (intPolyEval T F / a) (E 2 X)
structure BoundedSpecialization2 {κ : Type} (s : κ → ℂ) (G : ControlAssignment κ) (pt : integralClosureSubring G.x →+* ℂ) (X Z : ℕ) : Prop where
  le : G.n ≤ X ∧ G.M ≤ X
  int : ∀ i, Condition G.x (G.M * G.ξ i) X
  right_base_of_compatible_forms : ∀ j, Condition G.ξ (G.x j) X
  ev : ∀ i, val pt (G.ξ i) = s i
  vanishingImpliesZero : ∀ a, Condition G.x a Z → val pt a = 0 → a = 0
  rel : ∀ f : MvPolynomial κ ℤ, HasPermutationExpansion f X (2 ^ X) → aeval s f = 0 → aeval G.ξ f = 0
  alg : ∀ P : MvPolynomial κ ℂ, productCoeff X P → eval s P = 0 → eval (fun i => G.j (G.ξ i)) P = 0
def boundedSpecializationExists : Prop := ∀ (κ : Type) [Fintype κ] (s : κ → ℂ) (k R : ℕ), ScaleAtLeast65536 R → Fintype.card κ ≤ R →
  ∃ G pt X, R ≤ X ∧ X ≤ E ((k + R + 9) * (R + 1)) R ∧ G.n ≤ R ∧ BoundedSpecialization2 s G pt X (E k X)
def boundedAuxiliaryFamilyExists : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K) (X Y : ℕ), ScaleAtLeast65536 X → n ≤ X →
  E (20 * n + 20) X ≤ Y → AlgebraicIndependent ℚ x → Φ.card ≤ X → (∀ φ ∈ Φ, φ ≠ 0 ∧ Condition x φ X) → ∃ (Ψ : Finset K) (N e : ℕ),
    Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧ N ≤ Y ∧ e ≤ Y ∧ Ψ.card ≤ Y ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ Condition x ψ Y) ∧
      ∀ a, ∃ t : Fin n → K, IsAdaptedTower Ψ N e a t ∧ ∀ ψ ∈ Ψ, Condition t (N * ψ) Y
def PolynomialGrowthBound2 : Prop := ∀ n R : ℕ, ScaleAtLeast65536 R → n ≤ R → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, Siegel2.FrobeniusProjectiveFiltration.diagonalEqualizer T (x i) Y (2 ^ Y)) →
  Module.finrank (baseKernel T) (IntermediateField.adjoin (baseKernel T) (Set.range x)) ≤ Y → (∀ φ : integralClosureSubring T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ E 2 R ∧ ∀ 𝔪 : Ideal (integralHull T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : integralHull T) ∈ 𝔪
def boundedInertiaAndExtension : Prop := ∀ (ζ : ℂ) R, ScaleAtLeast65536 R → IsIntegral ℤ ζ → flagWeightsSatisfy R ζ → ∃ c : ℕ, c ≤ E 5 R ∧ 0 < c ∧ U.IsBoundedIntegral2 c ζ ∧
  (∀ O σ, O.valuation (c : ℂ) = 1 → IsInertiaOnAlgebraic O σ → σ ζ = ζ) ∧
  ∀ (k : ComplexSubfield) [NumberField k], ∃ (k' : ComplexSubfield) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * c

variable {D : Datum2} (C : D.ThetaFamilyData) (ζ : ℂ)
def boundedThetaChartEquations (R : ℕ) : Prop := ∀ c₀, ∃ 𝓟 : Set (MvPolynomial (Fin (C.r 3)) ℂ), (∀ P ∈ 𝓟, productCoeff R P) ∧ ∀ u, IsAdapted C u →
  ((∀ P ∈ 𝓟, eval u P = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ embed2 (C.θ 3) c₀ x = u)
def BoundedInputData (R : ℕ) : Prop := ScaleAtLeast65536 R ∧ C.r 3 + 2 ≤ R ∧ flagWeightsSatisfy R ζ ∧ boundedThetaChartEquations C R
def residueSeparationBound (m c : ℕ) : Prop := ∀ l Y (Λ : BoxOutputIndex C ζ m l Y), 2 ≤ Y → ∀ x ∈ D.X, ∀ c₀, C.θ 3 x c₀ ≠ 0 → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, embed2 (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def primeFamilyWitnessBounds (t : Bool) (m₀ m c : ℕ) : Prop := ∀ y (k : ComplexSubfield) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.Support2 k y →
  C.HasIntegralHeightBound k y η → IsSubalgebraAdmissible D U y → D.IsCellProjection U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (errorSubspace C y O ↔ ¬ t) ∧ (t → ∃ σ, IsInertiaOnAlgebraic O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition2 C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ delta6 ∈ ℱ,
    ∃ (I : BoundedIndexData C m) (x : _) (k' : ComplexSubfield) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ FieldInequalityAt I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ isValuationSeparated I ζ m₀ c P' x y' v delta6 w
theorem residue_family_iff_witness_bounds (t : Bool) : H.ResidueSubspaceFamily t ↔ ForAllLevels fun _ C ζ => ∀ m₀, PowerValuesCommuteWithCells C → ∃ m c, primeFamilyWitnessBounds C ζ t m₀ m c := Iff.rfl
def explicitStabilizerConstants : Prop := ForAllLevels fun _ C ζ => ∀ m R, BoundedInputData C ζ R → m ≤ R → residueSeparationBound C ζ m (A 3 R)
open Classical in
def LocalLogApproximationAndSeparation : Prop := ForAllLevels fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, PowerValuesCommuteWithCells C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (embed2 (C.θ 3) c₀ p)) →
  ScaleAtLeast65536 X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → residueSeparationBound C ζ m₀ X → (∀ ψ ∈ Ψ, Condition t (N * ψ) X) →
  ∀ a m (I : BoundedIndexData C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : ComplexSubfield) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), IsAdaptedTower Ψ N e a t → I.c₀ = c₀ → ¬ I.t → FieldInequalityAt I ζ x (fun i => y i) → E 9 X ≤ P → y I.z ≠ 0 →
    IsSubalgebraAdmissible D U (x false) → D.IsCellProjection U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → isValuationSeparated I ζ m₀ (E 9 X) P x y v 𝒬 w
def ResidueSubspaceFamily (t : Bool) : Prop := ForAllLevels fun _ C ζ => ∀ m₀ R, BoundedInputData C ζ R → m₀ ≤ R → PowerValuesCommuteWithCells C → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ primeFamilyWitnessBounds C ζ t m₀ m c
def residueSeparationFromInputs : Prop := iteratedExponentialAckBound → GaloisEquivThetaRatios → boundedSpecializationExists → PolynomialGrowthBound2 → ThetaEquations → SlotPermutationRigidity → explicitStabilizerConstants
def localSeparationFromInputs : Prop := GaloisEquivThetaRatios → GaloisConjugationStatement → SlotPermutationRigidity → KummerInertiaRootGeneration → DifferenceCoefficientValuationBound → N.InertiaAutomorphismRoot → LocalLogApproximationAndSeparation
def inertiaPrimeFamilyFromInputs : Prop := iteratedExponentialAckBound → boundedInertiaAndExtension → explicitStabilizerConstants → GaloisConjugationStatement → Siegel2.uniformHeightOrSubspace.CartanConjugacy → Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement → ResidueSubspaceFamily true
def otherPrimeFamilyFromInputs : Prop := iteratedExponentialAckBound → scaledIntegralityTransitivity → GaloisEquivThetaRatios → boundedSpecializationExists → boundedAuxiliaryFamilyExists → boundedInertiaAndExtension → explicitStabilizerConstants → LocalLogApproximationAndSeparation → Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension → Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement → ResidueSubspaceFamily false
end PureShimuraBounds2.EffectiveResidueSeparation
