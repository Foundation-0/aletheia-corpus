/- Reading edition
States the propositional reduction steps of the argument, including a valuation-separation
condition on algebraic points, and records the implications linking these steps toward the
final conclusion.
-/

import P.Shimura.M.MasterHypothesisBundles
import P.MixedShimura.M.MonodromyAndPlaceCountingInputs

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.R
open Matrix Complex MvPolynomial PureShimura2 PureShimura2.H PureShimura2.Datum2 NumberField
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 IsSpanQuotient upper_companion)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair IsEquivariantSheetCover SubFamily)
open MixedShimura2.Special2 (coordinateRatio ht LaurentPoly isInertConjugate)
abbrev Place2 := ValuationSubring ℂ → Prop
def smallCols (D : Datum2) (y : Vec2 D.n ℝ) (v : SquareMatrix D.n ℤ) : Submodule ℤ (SquareMatrix D.n ℤ) := Submodule.span ℤ {w | DoubleBracketRelation D y v w}
def FinitenessStatement2 : Prop := ∀ (D : Datum2) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : ActionDatum) (R : pairConsistencyIndicator D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair g (Option d) e)) (Γ : Subgroup (SubFamily g)), 2 ≤ X → IsHeightBounded3 X h →
  MvPolynomial.X none ∣ h → IsEquivariantSheetCover (complexify2 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, sameValueAt 4 (R.ρ j γ).1.1 1) → IsFiniteUpToGroup X S Γ →
  HasSubalgebraBound R c₀ X S → ∃ r y n β remaining_condition T, ParabolicData R (complexify2 h) S Γ X r y n β remaining_condition T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.level2 3), IsSubalgebraAdmissible D U (R.pt false s.2.1) → D.IsCellProjection U N v →
      Small2 D (R.pt false s.2.1) (X ^ c) ∨ ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∃ w ∈ smallCols D (R.pt false s.2.1) v, ∀ i v',
          ((∃ b, HasTaggedMatrixLimit D (fun u => R.pt false (β i u).1) b ∧ HasTaggedMatrixLimit D (fun u => R.pt true (β i u).1) (act2 (κ i).1 b)) →
            R.pt true s.2.1 ≠ act2 (κ i).1 (R.pt false s.2.1) → IsSpanQuotient K c fun γ : Γ => lam R l (gatherAt l w) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → IsSpanQuotient K c fun γ : Γ => lam R l (gatherAt l w) v' (κ i) (T i) γ false)
def CanonicalHeights2 : Prop := ForAllLevels fun D C ζ => ∀ m n, kernelLevelBound C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : BoundedIndexData C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), GaussianFiltrationData I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  IsSubalgebraAdmissible D U (x false) → D.IsCellProjection U N₀ v →
  Small2 D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (levelPowerOperator : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < levelPowerOperator ∧ levelPowerOperator ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : BoxOutputIndex C ζ m₀ l Y), l.Prime → ¬ l ∣ levelPowerOperator → 2 ≤ Y → ∃ w ∈ smallCols D (x false) v,
    ∃ (G : BoundedRepresentation Λ L) (altEval : integralClosureSubring T →+* ℂ) (O : ValuationSubring L), GaussianFiltrationData I ζ x S X Z T ξ altEval N ∧ G.withinBounds I ξ ∧ G.IsSpecialization3 I (val altEval) x ∧
      SeparatedByPoints T (G.K T ξ) (T 0 * aeval T J) ∧ Siegel2.FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[baseKernel T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, IsTranslationBound Λ G.U (Siegel2.uniformHeightOrSubspace.bracket2 O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[baseKernel T] L), B.card * K ≤ c * Module.finrank (baseKernel T) (G.K T ξ) ∧ IsSaturated2 O B ∧
        ∀ σ : L ≃ₐ[baseKernel T] L, O.valuation (σ (ξ I.z)) < 1 → SubmoduleModel Λ (gatherAt l w) v' ξ G.U (Siegel2.uniformHeightOrSubspace.bracket2 O σ) I.t → upper_companion (G.K T ξ) σ ∈ B
def isValuationSeparated {D : Datum2} {C : D.ThetaFamilyData} {m : ℕ} (I : BoundedIndexData C m) (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → Vec2 D.n ℝ) {k : ComplexSubfield} (y : Fin m → k) (𝒬 : Place2) : Prop :=
  (∀ O, 𝒬 O → (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1) ∧
  ∀ l Y (Λ : BoxOutputIndex C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ N₁ : ℕ, 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ v, eligible C (x false) v → ∃ v',
    ∀ O O' : ValuationSubring ℂ, 𝒬 O → (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → O.valuation (N₁ : ℂ) = 1 →
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → relMatrix I Λ (gatherAt l v) v' P x (fun i => y i) O' I.t
def SchemeClassFromZeroBound : Prop := ForAllLevels fun D C ζ => ∀ m₀ m c₁, kernelLevelBound C → HasSmallPrimeLevelStructure C ζ m₀ → PowerValuesCommuteWithCells C → ∃ c : ℕ, ∀ (I : BoundedIndexData C m) x (k : ComplexSubfield) [NumberField k]
  (y : Fin m → k) (P : ℕ) 𝒬, FieldInequalityAt I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → 2 ≤ P → isValuationSeparated I ζ m₀ c₁ P x y 𝒬 →
  Small2 D (x false) (P ^ c) ∨ LaurentPoly k 𝒬 (ht y / P + P ^ c)
open Classical in
def jacobsonEtaleLiftsUnderLocalization : Prop := ForAllLevels fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (embed2 (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : BoundedIndexData C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : Place2),
    IsAdaptedTower Ψ N e a t → I.c₀ = c₀ → ¬ I.t → FieldInequalityAt I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    isValuationSeparated I ζ m₀ c P x y 𝒬
def ResidueSubspaceFamily (t : Bool) : Prop := ForAllLevels fun D C ζ => ∀ m₀, ∃ m c : ℕ, ∀ y y' (k : ComplexSubfield) [NumberField k] ξ (P : ℕ), ThetaCoordinatesOver C y k ξ → C.Support2 k y' → 2 ≤ P →
  ∃ ℱ : Finset Place2, ℱ.card ≤ P ^ c ∧ LaurentPoly k (fun O => (errorSubspace C y O ↔ ¬ t) ∧
      (t → isInertConjugate (coordinateRatio (C.θ 3 y)) (coordinateRatio (C.θ 3 y')) O ∧ y' ∉ orbitSet (D.level2 3) {y}) ∧ ∀ 𝒬 ∈ ℱ, ¬ 𝒬 O) (ht ξ / P + P ^ c) ∧
    ∀ 𝒬 ∈ ℱ, ∃ (I : BoundedIndexData C m) (x : _) (k' : ComplexSubfield) (_ : NumberField k') (η : Fin m → k'), k ≤ k' ∧ x false = y ∧ FieldInequalityAt I ζ x (fun i => η i) ∧
      η I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c * Module.finrank ℚ k ∧ ht η ≤ P ^ c * (ht ξ + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' η ∧ isValuationSeparated I ζ m₀ c P' x η 𝒬
def GeometryFromTransportAndInverse : Prop := StabilizerSubspaceBound → FinitenessStatement2
def MainReduction10 : Prop := FinitenessStatement2 → CanonicalHeights2
def AuxReduction : Prop := MixedShimura2.Special2.WeightedTensor → MixedShimura2.Special2.ValuationDominationCountStatement → CartanTransferAlongBracket → CanonicalHeights2 → SchemeClassFromZeroBound
def otherPrimeFamilyFromInputs : Prop := MixedShimura2.Special2.WeightedTensor → MixedShimura2.Special2.GlobalSections2 → jacobsonEtaleLiftsUnderLocalization → ResidueSubspaceFamily false
def MainStepReduction2 : Prop := MixedShimura2.Special2.WeightedTensor → SchemeClassFromZeroBound → ResidueSubspaceFamily true → ResidueSubspaceFamily false → ∀ S : Scheme2, (∀ D, PowerValuesCommuteWithCells (S.C D)) → uniformCoordinateSystemBound S → uniformKernelLevelBound S → SmallOrValuationBound S
end MixedShimura3.R
