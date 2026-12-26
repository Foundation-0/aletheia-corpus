/- Reading edition
Defines the algebraic ingredients such as degree bounds, Jacobian witnesses at residue
points, cut-out criteria and localized primes, and assembles them to transfer
effective-case statements to the smooth case.
-/

import P.Varieties.F.FinitenessConditionsForSmoothModels
import P.Varieties.D.DefinabilityLawsAndMainAssembly

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.SmoothCase2

namespace ProjectiveVarieties2.W

def SmoothnessLaws : Prop := ∀ (N n : ℕ) (A : Type) [CommRing A] (I : Ideal (Poly2 N A)),
  (∀ d a b, importedIsModel n d a b I → ImportedIsSmooth n I ∧ (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ∧
    ∀ D, d ≤ D → importedIsModel n D a b I) ∧ (ImportedIsSmooth n I → (∀ g : GL (Fin N) A, ImportedIsSmooth n (move g I)) ∧
      (∀ (B : Type) [CommRing B] (ψ : A →+* B), ImportedIsSmooth n (I.map (map ψ))) ∧ (Nontrivial A → n + 1 ≤ N))

def algebraicDegreeBound : Prop := HasComputableWitness fun σ D => ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L]
  (G : Fin c → Poly2 c F) (x : Fin c → L) (t : Poly2 c F), (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) →
  aeval x (jacobianMinor G id id) ≠ 0 → t.totalDegree ≤ 1 →
    ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0

def JacobianPrimitiveElement : Prop := ∀ (N c D : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (O : ValuationSubring K) (ξ : Fin N → L) (κ : Fin c → Fin N) (I : Ideal (Poly2 N O)) (t : Fin N → O)
  (x : Fin N → ResidueField O) (χ : Polynomial (IntermediateField.adjoin K (ξ '' (Set.range κ)ᶜ))),
  (∀ f, f ∈ I ↔ aeval ξ (map O.subtype f) = 0) → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (AlgebraicIndependent K fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Subring.closure (algebraMap K L '' O ∪ ξ '' (Set.range κ)ᶜ)) (ξ i)) → χ ≠ 0 → χ.natDegree ≤ D →
  Polynomial.aeval (∑ i, (t i : K) • ξ i) χ = 0 →
  (∀ (k : Type) [Field k] (φ : ResidueField O →+* k) (z : Fin N → k), (∀ f ∈ I, eval₂ (φ.comp (residue O)) z f = 0) →
    (∀ i ∉ Set.range κ, z i = φ (x i)) → ∑ i, φ (residue O (t i)) * (z i - φ (x i)) = 0 → z = φ ∘ x) →
    ∃ f ∈ I, ∃ m ≤ D, f.IsHomogeneous m ∧ ((∃ g ∈ I, eval₂ (residue O) x g ≠ 0) → eval₂ (residue O) x f ≠ 0) ∧
      ∀ G : Fin c → Poly2 N O, (∀ j, G j ∈ I) → (∀ g ∈ I, eval₂ (residue O) x g = 0) →
        eval₂ (residue O) x (jacobianMinor G id κ) ≠ 0 →
          ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * residue O (t (κ j))

def NoetherPositionExists : Prop := ∀ (N n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (I : Ideal (Poly2 N k))
  (w : Fin (n + 1) → Fin N → k), ImportedIsSmooth n I → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → LinearIndependent k w →
  ∃ (g : GL (Fin N) k) (κ : Fin (N - (n + 1)) → Fin N), κ.Injective ∧
    (∀ (K : Type) [Field K] (φ : k →+* K) x, On2 (move g I) φ x → ∃ i ∉ Set.range κ, x i ≠ 0) ∧
      ∀ v : Fin N → k, g.val.mulVec v ∈ Submodule.span k (Set.range w) → (∀ i ∉ Set.range κ, v i = 0) → v = 0

def IntegralOverProjection : Prop := ∀ (N : ℕ) (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] (ι : A →+* B) (I : Ideal (Poly2 N A))
  (S : Set (Fin N)) (ξ : Fin N → B), (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → (∀ f ∈ I, eval₂ ι ξ f = 0) →
  (∀ (k : Type) [Field k] (φ : ResidueField A →+* k) x, On2 I (φ.comp (residue A)) x → ∃ i ∈ S, x i ≠ 0) →
    ∀ i, IsIntegral (Subring.closure (Set.range ι ∪ ξ '' S)) (ξ i)

def residualReductionStatement (Q : ∀ (dim3 N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (Poly2 N O)), Prop) : Prop :=
  HasComputableWitness fun σ D => σ ≤ D ∧ ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (Poly2 N K)),
    N + d ≤ σ → importedIsModel n d a b I → ImportedIsSmooth n (I.comap (map O.subtype)) → Q D N n K O (I.comap (map O.subtype))

def residualJacobianWitness : Prop := residualReductionStatement fun D N n K _ O J => IsAlgClosed K → ∀ x : Fin N → ResidueField O, x ≠ 0 →
  (∀ f ∈ J, f.IsHomogeneous D → eval₂ (residue O) x f = 0) → On2 J (residue O) x ∧ ∃ (G : Fin (N - (n + 1)) → Poly2 N O)
    (κ : _), (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (jacobianMinor G id κ) ≠ 0

def generatorsCutOutReduction : Prop := residualReductionStatement fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → Poly2 N O), IsDiscreteValuationRing O →
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) →
    MinorsNonvanishing (N - (n + 1)) G ∧ ∀ (k : Type) [Field k] (φ : O →+* k) x, On2 (gen G) φ x → On2 J φ x

def localizedPrimeAtPoint : Prop := ∀ (N c : ℕ) (A k : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field k]
  (φ : A →+* k) (G : Fin c → Poly2 N A) (κ : Fin c → Fin N) (x : Fin N → k), (∀ j, eval₂ φ x (G j) = 0) →
  eval₂ φ x (jacobianMinor G id κ) ≠ 0 → ∃ P : Ideal (Poly2 N A), P.IsPrime ∧ (∀ u, C u ∈ P → u = 0) ∧
    ∀ f, f ∈ P ↔ ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen G

def dvrReductionStatement (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (Poly2 N O)), Prop) :
    Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (Poly2 N K)),
  IsDiscreteValuationRing O → importedIsModel n d a b I → ImportedIsSmooth n (I.comap (map O.subtype)) →
    Q N n d a b K O (I.comap (map O.subtype))

def CutOutInWeight2 : Prop := dvrReductionStatement fun N n _ _ _ _ _ O J => ∀ (q : ℕ) (G : Fin q → Poly2 N O), (∀ j, G j ∈ J) →
  MinorsNonvanishing (N - (n + 1)) G → (∀ (k : Type) [Field k] (φ : O →+* k) x, On2 (gen G) φ x → On2 J φ x) →
    IsLocalCompleteIntersection (N - (n + 1)) G ∧ hom_isSaturated (gen G) = J

def Order : Prop := dvrReductionStatement fun N _ _ _ _ _ _ O J => ∀ π : O, Irreducible π → J.IsPrime ∧ Flat J ∧
  (hom_isSaturated (J ⊔ Ideal.span {C π})).IsPrime ∧ ∀ l, X l ∉ hom_isSaturated (J ⊔ Ideal.span {C π}) ∧ ∀ (f : Poly2 N O) (m : ℕ), f ∉ J →
    f.IsHomogeneous m → ∃ (k e : ℕ) (f₀ : Poly2 N O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ hom_isSaturated (J ⊔ Ideal.span {C π}) ∧
      X l ^ e * f - C π ^ k * f₀ ∈ J

def CanonicalOfCompleteIntersection : Prop := dvrReductionStatement fun N n d a b _ _ O J => ∀ (q : ℕ) (G : Fin q → Poly2 N O),
  (∀ j, (G j).IsHomogeneous d) → n + 1 ≤ N → IsLocalCompleteIntersection (N - (n + 1)) G → hom_isSaturated (gen G) = J → ∃ e γ, DeterminantChartData n a b e J γ

def degreeUpgradeWithGoodReduction : Prop := HasComputableWitness fun σ D => ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (Poly2 N K)), N + d ≤ σ →
  importedIsModel n d a b I → importedIsModel n D a b I ∧ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → HasSmoothModelAt n O I →
    GoodReduction2 n D a b O I

def TransferToSmoothCase : Prop := (EffectiveCase2.Torsion2 → SmoothCase2.Torsion2) ∧ (EffectiveCase2.ComputableModelFiniteness → SmoothCase2.ComputableModelFiniteness)

structure ReductionSteps3 : Prop where
  additionLawsExistIff : DirectionsIncluded → ArithmeticComputability2 → SmoothnessLaws
  degBound : DirectionsIncluded → ArithmeticComputability2 → algebraicDegreeBound
  directions_computable : DirectionsIncluded → ArithmeticComputability2 → JacobianPrimitiveElement
  position : DirectionsIncluded → ArithmeticComputability2 → LinearNormalizationExists → NoetherPositionExists
  blockOfSubmodules : DirectionsIncluded → ArithmeticComputability2 → IntegralOverProjection
  baseData5 : DirectionsIncluded → ArithmeticComputability2 → SmoothnessLaws → algebraicDegreeBound → JacobianPrimitiveElement → NoetherPositionExists → IntegralOverProjection → residualJacobianWitness
  orderInput : DirectionsIncluded → ArithmeticComputability2 → SmoothnessLaws → residualJacobianWitness → generatorsCutOutReduction
  cutInput : DirectionsIncluded → ArithmeticComputability2 → localizedPrimeAtPoint
  cut : DirectionsIncluded → ArithmeticComputability2 → SmoothnessLaws → localizedPrimeAtPoint → CutOutInWeight2
  order : DirectionsIncluded → ArithmeticComputability2 → Order
  generator : DirectionsIncluded → ArithmeticComputability2 → LocalChartUnitExists → Order → CanonicalOfCompleteIntersection
  etaInput : DirectionsIncluded → ArithmeticComputability2 → SmoothnessLaws → generatorsCutOutReduction → CutOutInWeight2 → CanonicalOfCompleteIntersection → degreeUpgradeWithGoodReduction
  effective_height_results : DirectionsIncluded → ArithmeticComputability2 → ComputableMonotoneMajorant → degreeUpgradeWithGoodReduction → TransferToSmoothCase

theorem cases_of_input_bound (o : DirectionsIncluded) (e : ArithmeticComputability2) (q : ReductionSteps3) (hConductorInput : LinearNormalizationExists) (hPatchInput : LocalChartUnitExists)
    (hValuationInput : ComputableMonotoneMajorant) : TransferToSmoothCase :=
  have hQAux := q.additionLawsExistIff o e
  have hDegBound12 := q.degBound o e
  have hAuxBound12 := q.directions_computable o e
  have hPosition := q.position o e hConductorInput
  have hBlock3 := q.blockOfSubmodules o e
  have hBlockEstimate := q.baseData5 o e hQAux hDegBound12 hAuxBound12 hPosition hBlock3
  have hBlockConsequence := q.orderInput o e hQAux hBlockEstimate
  have hCutInput2 := q.cutInput o e
  have hCut := q.cut o e hQAux hCutInput2
  have hOrder := q.order o e
  have hGenerator2 := q.generator o e hPatchInput hOrder
  have hCombinedEstimate3 := q.etaInput o e hQAux hBlockConsequence hCut hGenerator2
  have hEffectiveHeight := q.effective_height_results o e hValuationInput hCombinedEstimate3
  hEffectiveHeight

end ProjectiveVarieties2.W
