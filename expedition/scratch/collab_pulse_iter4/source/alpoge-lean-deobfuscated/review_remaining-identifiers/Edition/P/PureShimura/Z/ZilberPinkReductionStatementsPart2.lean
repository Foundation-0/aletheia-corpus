/- Reading edition
Defines the intermediate statements of a height-reduction argument, covering analytic disc
bounds, generated field degree bounds, cusp asymptotics, monodromy valuations, and the
implication chains that assemble them into canonical height and scheme bounds.
-/

import P.PureShimura.H.HeightBoundsForAnalyticFamilies

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology Metric NumberField
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay IsValuationCompatible netParams shiftedRenamedPoly IsInertiaOnAlgebraic isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber SubFamily)
def AnalyticDiscDistortionBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ (β : ℂ → Vec2 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, Eqv D ((R / (R - ‖t - z‖)) ^ c) (β z) (β t)
def ConnectedCoverTranscendence : Prop := ∀ (D : Datum2) (g : ActionDatum) (R : pairConsistencyIndicator D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) Γ j, IsEquivariantSheetCover h S Γ → IsConnected S →
    ∃ U, FunctionalTranscendence.WittMultiIndex D ((fun p => R.pt j p.2.1) '' S) ((fun γ => (R.ρ j γ).1) '' Γ) U
def LatticeIndexBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ U V y N, D.TorsionMatrixCompatibility U y → D.TorsionMatrixCompatibility V y → V ≤ U → (∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ V) →
  D.shiftDerivation V = V → D.PrimePowerOrbitLocalSpec U N → ∃ N' ≤ (N + 2) ^ c, D.PrimePowerOrbitLocalSpec V N'
variable {D : Datum2} {C : D.ThetaFamilyData} {m n : ℕ} (I : BoundedIndexData C m) {L : Type} [Field L] [CharZero L] {g : ActionDatum}
abbrev baseMultiplicity (g : ActionDatum) (n m : ℕ) := ParameterFiberPair g (Option (Fin n)) (Fin m)
structure RestrictsWithDiagonal (ζ : ℂ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (R : pairConsistencyIndicator D g)
    (S : Set (baseMultiplicity g n m)) (Γ : Subgroup (SubFamily g)) : Prop where
  bas : IsTranscendenceBasis ℚ T ∧ ∀ i, ξ i ∈ integralClosureSubring T
  nd : ¬ X 0 ∣ J ∧ IsHeightBounded3 Y (shiftedRenamedPoly J) ∧ J.totalDegree ≤ Y
  cast_val_of_dvd : IsEquivariantSheetCover (complexify2 (shiftedRenamedPoly J)) S Γ ∧ IsConnected S ∧ IsFiniteUpToGroup Y S Γ ∧ ∀ γ ∈ Γ, ∀ j, sameValueAt 4 (R.ρ j γ).1.1 1
  periodPoints2 : ∀ p ∈ S, FieldInequalityAt I ζ (R.pt · p.2.1) p.2.2 ∧ ∃ φ : integralClosureSubring T →+* ℂ, p.1 = netParams (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[baseKernel T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ integralClosureSubring T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * intPolyEval T J) ^ k
def IsSpecialization4 {ζ m₀ l Y} {Λ : BoxOutputIndex C ζ m₀ l Y} (G : BoundedRepresentation Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) (R : pairConsistencyIndicator D g) (φ : L → ℂ) (p : baseMultiplicity g n m) :
    Prop := p.1 = netParams (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.IsSpecialization3 I φ (R.pt · p.2.1)
def UniformOverClosedFields (P : ∀ (D : Datum2) (C : D.ThetaFamilyData) (_ : ℂ) (m n : ℕ) (L : Type) [Field L] [CharZero L],
    BoundedIndexData C m → (Fin (n + 1) → L) → (Fin m → L) → ℕ → Prop) : Prop := ForAllLevels fun D C ζ => ∀ m n, kernelLevelBound C → ∃ c : ℕ,
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] I T ξ, P D C ζ m n L I T ξ c
def growthProp : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData), ∃ c : ℝ, ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ thetaMonomialSum D (C.θ 3) (C.𝒯 3) y →
  ∃ γ ∈ D.level2 3, ‖act2 γ y‖ ≤ c * (1 + Y)
def GaloisConjugationStatement : Prop := ForAllLevels fun D C ζ => ∀ (σ : ℂ ≃+* ℂ) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, C.θ 3 x c₀ ≠ 0 → σ ζ = ζ →
  (∀ c, σ (embed2 (C.θ 3) c₀ x c) = embed2 (C.θ 3) c₀ x' c) → ∃ u, C.GaloisCompatibleData σ x x' u
def PeriodRepresentationOfChartBounds : Prop := UniformOverClosedFields fun D _ ζ _ _ _ _ _ I T ξ c => ∀ x S X Z ev N, GaussianFiltrationData I ζ x S X Z T ξ ev N → X ^ c ≤ Z → ∃ (g : ActionDatum) (R : pairConsistencyIndicator D g),
  ∃ J 𝒮 Γ, RestrictsWithDiagonal I ζ T ξ (X ^ c) J R 𝒮 Γ ∧ ∃ p ∈ 𝒮, p.1 = netParams (fun i => val ev (T i)) ∧ (R.pt · p.2.1) = x ∧ p.2.2 = S
def sourceThreeBounds : Prop := UniformOverClosedFields fun D _ ζ _ _ _ _ _ I T ξ c => ∀ S X Z ev N Y J g (R : pairConsistencyIndicator D g) 𝒮 Γ,
  ImportedModel (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → RestrictsWithDiagonal I ζ T ξ Y J R 𝒮 Γ → HasSubalgebraBound R c Y 𝒮
def GeneratedFieldDegreeBound : Prop := UniformOverClosedFields fun _ C ζ _ _ L _ _ I T ξ c => ∀ S X Z ev N m₀ l Y (Λ : BoxOutputIndex C ζ m₀ l Y) (G : BoundedRepresentation Λ L),
  ImportedModel (F := ℂ) S X Z T ξ ev N → 2 ≤ X → G.withinBounds I ξ → (∀ j a, diagonalEqualizer T (N ^ Y * G.U j a) ((X + Y) ^ c) (2 ^ (X + Y) ^ c)) ∧
    FiniteDimensional (baseKernel T) (G.K T ξ) ∧ Module.finrank (baseKernel T) (G.K T ξ) ≤ X * Y ^ 2
def HomogeneousHeightComparison : Prop := UniformOverClosedFields fun D C ζ _ _ L _ _ I T ξ _ => ∀ Y J g (R : pairConsistencyIndicator D g) 𝒮 Γ m₀ l Y' (Λ : BoxOutputIndex C ζ m₀ l Y'), RestrictsWithDiagonal I ζ T ξ Y J R 𝒮 Γ →
  ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ G : BoundedRepresentation Λ L, G.withinBounds I ξ ∧ IsSpecialization4 I G T ξ R G.j p₀ ∧
    (∀ p ∈ 𝒮, ∃ φ : integralClosureSubring T →+* ℂ, IsSpecialization4 I G T ξ R (val φ) p) ∧
    (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[baseKernel T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ IsSpecialization4 I G T ξ R (fun a => G.j (σ a)) p) ∧
    ∀ σ : L ≃ₐ[baseKernel T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, IsSpecialization4 I G T ξ R (fun a => G.j (σ a)) p
def AuxiliaryVanishing : Prop := UniformOverClosedFields fun D C ζ _ _ L _ _ I T ξ _ => ∀ x S X Z ev N Y J g (R : pairConsistencyIndicator D g) 𝒮 Γ m₀ l Y' (Λ : BoxOutputIndex C ζ m₀ l Y') (G : BoundedRepresentation Λ L),
  GaussianFiltrationData I ζ x S X Z T ξ ev N → RestrictsWithDiagonal I ζ T ξ Y J R 𝒮 Γ → 2 ≤ Y' → G.withinBounds I ξ → SeparatedByPoints T (G.K T ξ) (T 0 * aeval T J)
def HasCuspLimitPair (R : pairConsistencyIndicator D g) (β : ℂ → StepFiber g (Fin m)) (κ : D.level2 3) : Prop := ∃ b, C.θ 3 b I.c₀ ≠ 0 ∧
  HasTaggedMatrixLimit D (fun u => R.pt false (β u).1) b ∧ HasTaggedMatrixLimit D (fun u => R.pt true (β u).1) (act2 κ.1 b)
def TaggedLimitProperty : Prop := UniformOverClosedFields fun D _ ζ _ _ _ _ _ I T ξ _ => ∀ X (Y : ℕ) J g (R : pairConsistencyIndicator D g) 𝒮 Γ r y k β remaining_condition M, Is I X ξ →
  RestrictsWithDiagonal I ζ T ξ Y J R 𝒮 Γ → ParabolicData R (complexify2 (shiftedRenamedPoly J)) 𝒮 Γ Y r y k β remaining_condition M → ∀ i, isAlgebraicAlongCurve r y (fun u => (β i u).2 I.z) ∧
    ((∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) → (I.t → ∃ κ, HasCuspLimitPair I R (β i) κ) ∧ (¬ I.t → R.ρ false (M i) ≠ 1))
def TranslationBoundsAndSubmoduleCriterion : Prop := UniformOverClosedFields fun D C ζ _ _ _ _ _ I T ξ _ => ∀ Y J g (R : pairConsistencyIndicator D g) 𝒮 (Γ : Subgroup (SubFamily g)) r y β (e : ℕ) (M γ : Γ) κ u₀ O
  m₀ l Y' (Λ : BoxOutputIndex C ζ m₀ l Y') v v', RestrictsWithDiagonal I ζ T ξ Y J R 𝒮 Γ → IsUpperRayLift 𝒮 r y β → IsAdaptedPoint r y u₀ O → l.Prime →
  (∀ u ∈ upperHalf, β (u + e) = actFiber M.1 (β u)) → IsNilpotent ((R.ρ false M).1.1 - 1) → (I.t → HasCuspLimitPair I R β κ) →
  let U := fun j => Λ.U I.c₀ (R.pt j (actFiber γ.1 (β u₀)).1)
  (I.t → ∃ g, IsTranslationBound Λ U O g) ∧ (SubmoduleModel Λ v v' (β u₀).2 U O I.t → lam R l v v' κ M γ I.t)
def MainReduction10 : Prop := FinitenessStatement2 → PeriodRepresentationOfChartBounds → sourceThreeBounds → GeneratedFieldDegreeBound → HomogeneousHeightComparison → AuxiliaryVanishing → TaggedLimitProperty → TranslationBoundsAndSubmoduleCriterion → Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution → Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder → Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation → Siegel2.uniformHeightOrSubspace.QuotientDensityBound →
  Siegel2.uniformHeightOrSubspace.UnionDensityBound → FunctionalTranscendence.recursive_bound_spec → CanonicalHeights2
def AuxReduction : Prop := Siegel2.FrobeniusProjectiveFiltration.ModelWithNormalizedGenerator → Siegel2.FrobeniusProjectiveFiltration.AuxiliaryElementExists → Siegel2.FrobeniusProjectiveFiltration.vanishingCriterion → Siegel2.uniformHeightOrSubspace.BoundedSeminormKernelGenerators → Siegel2.uniformHeightOrSubspace.valuationTransfer → Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds → Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound → ExtendAutomorphismMatchingValuation → GeneratedFieldDegreeBound → CanonicalHeights2 → SchemeClassFromZeroBound
def PowerValuesCommuteWithCells (C : D.ThetaFamilyData) : Prop := ∀ σ y u U N v, C.GaloisCompatibleData σ y y u → IsSubalgebraAdmissible D U y → D.IsCellProjection U N v → ∀ M, 0 < M → sameValueAt M (u M * v) (v * u M)
def CellCommutationForAllSchemes : Prop := F.SpecialLieStructure → GaloisTransportOfLieDomains → StabilizerFixesCentralizerModLevel → ∀ (S : Scheme2) D, PowerValuesCommuteWithCells (S.C D)
open Classical in
def jacobsonEtaleLiftsUnderLocalization : Prop := ForAllLevels fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, PowerValuesCommuteWithCells C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (embed2 (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : BoundedIndexData C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : ComplexSubfield) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), IsAdaptedTower Ψ N e a t → I.c₀ = c₀ → ¬ I.t → FieldInequalityAt I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    IsSubalgebraAdmissible D U (x false) → D.IsCellProjection U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → isValuationSeparated I ζ m₀ c P x y v 𝒬 w
def ValuationSeparationAssembly : Prop := GaloisConjugationStatement → SlotPermutationRigidity → explicitStabilizerConstants → ExtendAutomorphismMatchingValuation → KummerInertiaRootGeneration → DifferenceCoefficientValuationBound → N.InertiaAutomorphismRoot → jacobsonEtaleLiftsUnderLocalization
def ResidueSubspaceFamily (t : Bool) : Prop := ForAllLevels fun D C ζ => ∀ m₀, PowerValuesCommuteWithCells C → ∃ m c : ℕ, ∀ y (k : ComplexSubfield) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.Support2 k y →
  C.HasIntegralHeightBound k y η → IsSubalgebraAdmissible D U y → D.IsCellProjection U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (errorSubspace C y O ↔ ¬ t) ∧ (t → ∃ σ, IsInertiaOnAlgebraic O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition2 C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ delta6 ∈ ℱ,
    ∃ (I : BoundedIndexData C m) (x : _) (k' : ComplexSubfield) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ FieldInequalityAt I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ isValuationSeparated I ζ m₀ c P' x y' v delta6 w
def inertiaPrimeFamilyFromInputs : Prop := GaloisConjugationStatement → explicitStabilizerConstants → Siegel2.uniformHeightOrSubspace.CartanConjugacy → Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement → ResidueSubspaceFamily true
def otherPrimeFamilyFromInputs : Prop := PrimeAvoidanceFiniteness → ThetaEquations → TowerCompletionExists → jacobsonEtaleLiftsUnderLocalization → Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension → Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement → ResidueSubspaceFamily false
def SchemeConclusionFromPrimeFamilies : Prop := F.SpecialLieStructure → Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound → SchemeClassFromZeroBound → ResidueSubspaceFamily true → ResidueSubspaceFamily false → ∀ S : Scheme2, (∀ D, PowerValuesCommuteWithCells (S.C D)) → uniformCoordinateSystemBound S → uniformKernelLevelBound S → PrimeSumHeightBound2 S
end PureShimura2.H
