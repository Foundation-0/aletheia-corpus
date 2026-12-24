/- Reading edition
States the chain of Jacobian-chart, place, section-growth and model-boundedness
statements, then combines them to deduce uniform level bounds for fields of general type
of bounded transcendence degree.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.UniformPoints.S.SmoothAffineChartsStatement
import P.UniformPoints.A.AutomorphicZilberPinkAssembly
import P.UniformPoints.G.GeneralPositionStatementBundles

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Set GT Module
open UniformBounds2 (ForAllFieldExtensions ForAllAlgClosedCharZero ForAllFinGenExtensions ForAllDerivationBases TranscendenceBasisWithDualDerivations FinitelyGeneratedExtension HasLogJacobianValuationBound TaggedIndex IsValuationAdaptedBasis IsValuationUniformizer PreservesValuationRingOn inWidth HasNonzeroTaggedElement FinitenessOverClosure ht weightedDerivationSpace)
open SmoothHypersurfaces2.Vojta (HasComputableWitness)
open BoundContext (defectIdeal Over)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open Fintype (card)
open Coordinates4 (Qbar)
open Complexes.FirstOrder3
section cmFieldPropertiesProof
variable (k : Type) {K ι : Type} (σ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι]
def JacobianRankPreserved (ξ : ι → K) : Prop := ∀ q : ι → k, defectIdeal k ξ ≤ defectIdeal k q → ∃ J : σ → ι, ∀ w : ι → k, (∀ F ∈ defectIdeal k ξ, ∑ i, w i * eval q (pderiv i F) = 0) → w ∘ J = 0 → w = 0
def Condition (x : ι → K) : Prop := ∀ b, x b ≠ 0 ∧ JacobianRankPreserved k σ fun l => x l / x b
variable {σ} [Fintype σ] [DecidableEq σ]
def isJacobianMinorWitness (ξ : ι → K) (J : σ → ι) (Δ : K) : Prop := Δ ∈ Algebra.adjoin k (range ξ) ∧ ∀ i ∉ range J, ∃ F ∈ defectIdeal k ξ, aeval ξ (pderiv i F) = Δ ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l F) = 0
def isIntegralChart (O : ValuationSubring K) (y : σ → K) : Prop := (∀ i, y i ∈ O) ∧ ∃ D', TranscendenceBasisWithDualDerivations (k := k) y D' ∧ ∀ a, PreservesValuationRingOn (D' a) O univ
variable {k} (D : σ → Derivation k K K)
def hasSectionGrowth (s l : ℕ) (x : ι → K) (u : K) : Prop := 0 < l ∧ u ≠ 0 ∧ TaggedIndex D l (fun O => (ht x O)⁻¹) u ∧ ∀ b > 0, finrank k (inWidth D (l * b)) ≤ (s * b) ^ card σ
def hDivLe (c : ℕ) (x : ι → K) : Prop := ∀ m > 0, ∃ g ≠ 0, TaggedIndex D m (fun O => ht x O ^ c) g
def ConductorBoundAtPowers (l : ℕ) (O : ValuationSubring K) (π : K) : Prop := ∀ j, ∀ t ∈ inWidth D (l * j), HasLogJacobianValuationBound D O (l * j) t (O.valuation π ^ j)
end cmFieldPropertiesProof
def ForAllEmbeddedDomainCoordinates (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → Condition k σ x → BoundedAlgebraicRelations2 k s x → hasSectionGrowth D s l x u → hDivLe D s x → p k K σ D M x l
def forAllGenerators (p : ∀ (k K σ ι : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι], (σ → Derivation k K K) → (ι → K) → Prop) : Prop :=
  ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), adjoin k (range ξ) = ⊤ → p k K σ ι D ξ

def smoothImpliesJacobianCriterion : Prop := forAllGenerators fun k _ σ _ _ _ _ _ _ _ _ ξ => Algebra.Smooth k (Algebra.adjoin k (range ξ)) → JacobianRankPreserved k σ ξ
def existsUnitJacobianMinor : Prop := forAllGenerators fun k _ σ ι _ _ _ _ _ _ _ ξ => IsAlgClosed k → JacobianRankPreserved k σ ξ → ∀ O, Over k O → (∀ l, ξ l ∈ O) →
  ∃ (J : σ → ι) (Δ : _), isJacobianMinorWitness k ξ J Δ ∧ O.valuation Δ = 1 ∧ IsTranscendenceBasis k (ξ ∘ J)
def jacobianMinorGivesChart : Prop := forAllGenerators fun k K σ ι _ _ _ _ _ _ _ ξ => ∀ (J : σ → ι) Δ O (u : σ → K) i, isJacobianMinorWitness k ξ J Δ → IsTranscendenceBasis k (ξ ∘ J) → (∀ l, ξ l ∈ O) → O.valuation Δ = 1 →
  IsValuationAdaptedBasis k O u i → (∀ j ≠ i, u j ∈ range ξ) → isIntegralChart k O (ξ ∘ J)
def existsPlaceWithLocalParameters : Prop := forAllGenerators fun k K σ _ _ _ _ _ _ _ _ ξ => ∀ Δ ∈ Algebra.adjoin k (range ξ), ∀ a, let p := fun O : ValuationSubring K => (∀ l, ξ l ∈ O) ∧ O.valuation Δ = 1 ∧ a ∉ O
  (∃ O, Over k O ∧ p O) → ∃ (O : _) (u : σ → K) (i : σ), IsValuationAdaptedBasis k O u i ∧ (∀ j ≠ i, u j ∈ range ξ) ∧ p O
def chartWronskianProperties : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ O (y : σ → K), Over k O → isIntegralChart k O y → map_log_jacobian_det D y ≠ 0 ∧ (∀ m g γ, HasLogJacobianValuationBound D O m g γ ↔ O.valuation g ≤ γ * O.valuation (map_log_jacobian_det D y) ^ m) ∧
  ∀ π, IsValuationUniformizer O π → ∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ p.totalDegree ≤ O.valuation (aeval y p)
def localChartsCoverPlaces : Prop := forAllGenerators fun k _ σ ι _ _ _ _ _ _ D x => IsAlgClosed k → 1 ∈ range x → Condition k σ x → (∀ O b, isChartPlace k x σ O b → ∃ J : σ → ι, isIntegralChart k O fun a => x (J a) / x b) ∧
  ∀ m g, (∀ O b, isChartPlace k x σ O b → HasLogJacobianValuationBound D O m g 1) → g ∈ inWidth D m
def upperThreshold (b : ℕ) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ (A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ) (Q : Option (Fin (n + 1)) → MvPolynomial (Fin (M + 1)) ℂ)
  (F : Fin (M + 1) → Fin b → MvPolynomial (Fin (M + 1)) ℂ), (∀ i, (A i).totalDegree ≤ b) ∧ (∀ o, (Q o).totalDegree ≤ b) ∧ (∀ c l, (F c l).totalDegree ≤ b) ∧
  let im := fun z c q => eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
  (∃ z q, im z 0 q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0) ∧ (∀ z q, im z 0 q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)) ∧ (∀ z c q, im z c q → ∀ l, eval q (F c l) = 0) ∧
    ∀ c q, (∀ l, eval q (F c l) = 0) → ∃ J : Fin n → Fin (M + 1), ∀ w : Fin (M + 1) → ℂ, (∀ l, ∑ i, w i * eval q (pderiv i (F c l)) = 0) → w ∘ J = 0 → w = 0
def irreducibleHasBoundedModel : Prop := ∀ n (P : MvPolynomial (Fin (n + 1)) ℂ), Irreducible P → ∃ b, upperThreshold b P
def boundedModelUltraproduct : Prop := ∀ (Γ : EncodedContext) b n (P : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), bigN Γ b → bigN Γ n → IsDefinablePolynomialFamily Γ P → IsFormula Γ fun a => Irreducible (P a) → upperThreshold (b a) (P a)
def uniformBoundedModel : Prop := HasComputableWitness fun s c => ∀ n ≤ s, ∀ P : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → Irreducible P → ∃ b ≤ c, upperThreshold b P
def uniformityOfBoundedModels : Prop := irreducibleHasBoundedModel → boundedModelUltraproduct → uniformBoundedModel
def modelGivesBlockCoordinates : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P, defectIdeal ℂ z = Ideal.span {P} → upperThreshold b P → ∃ M ≤ b, ∃ A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ, (∀ i, (A i).totalDegree ≤ b) ∧
  let x := fun i => aeval z (A i) / aeval z (A 0); Condition ℂ (Fin n) x ∧ (∀ i, z i ∈ adjoin ℂ (range x)) ∧ ∃ φ ≠ (0 : K), ∀ O, Over ℂ O → O.valuation φ * ht z O ≤ ht x O ^ b

def ComputableQuotientDenominatorBound : Prop := HasComputableWitness fun s a => ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), hasSectionGrowth D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ inWidth D (l * j), ∀ t' ∈ inWidth D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def sectionImprovementStep : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := map_log_jacobian_det D fun a => x (J a) / x b
  1 ∈ range x → isChartPlace k x σ O b → (isIntegralChart k O fun a => x (J a) / x b) → IsValuationUniformizer O π → TaggedIndex D m (fun O => ht x O ^ c) g → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g', TaggedIndex D (m + 2) (fun O => ht x O ^ (c + 4 * card σ)) g' ∧ O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def iteratedSectionImprovement : Prop := HasComputableWitness fun s e => ForAllEmbeddedDomainCoordinates s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, isChartPlace k x σ O b → (isIntegralChart k O fun a => x (J a) / x b) → IsValuationUniformizer O π → ConductorBoundAtPowers D (l * (2 * s + 1)) O π ∨
  ∃ g, TaggedIndex D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (map_log_jacobian_det D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g
def boundedSectionSpan : Prop := HasComputableWitness fun s B => ForAllEmbeddedDomainCoordinates s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds2.toFamily2 k U = weightedDerivationSpace D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds2.toFamily2 k x ^ B
def integralFunctionsAlgebraic : Prop := ∀ s, ForAllEmbeddedDomainCoordinates s fun k K σ _ _ _ _ _ D _ x l => ∀ j, ∀ f : K, (∀ O b π, isChartPlace k x σ O b → IsValuationUniformizer O π → ConductorBoundAtPowers D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def uniformLevelBound : Prop := HasComputableWitness fun s B => ForAllEmbeddedDomainCoordinates s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def levelBoundFromInputs : Prop := boundedVectorComparison → iteratedSectionImprovement → boundedSectionSpan → integralFunctionsAlgebraic → uniformLevelBound

def SectionGrowthLevelBound (s B : ℕ) (v : Prop) (k : Type) [Field k] : Prop := ∀ (K : Type) [Field K] [Algebra k K], FinitenessOverClosure k K → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D l u, 0 < n → TranscendenceBasisWithDualDerivations (k := k) (z ∘ Fin.succ) D →
  adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) → hasSectionGrowth D s l z u → (v → hDivLe D (n + 1) z) → l ≤ B
def complexLevelBound : Prop := HasComputableWitness fun s B => SectionGrowthLevelBound s B True ℂ
def generalFieldLevelBound : Prop := HasComputableWitness fun s B => ∀ (k : Type) [Field k] [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → SectionGrowthLevelBound s B False k
def complexLevelBoundFromModels : Prop := uniformBoundedModel → modelGivesBlockCoordinates → uniformLevelBound → complexLevelBound
def sectionsImplyWeightedSections : Prop := ForAllDerivationBases fun k _ σ _ _ _ _ _ z D => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → ∀ l > 0, inWidth D l ≠ ⊥ → hDivLe D (card σ + 1) z
def transferLevelBound : Prop := sectionsImplyWeightedSections → complexLevelBound → generalFieldLevelBound
def GeneralTypeLogT (n m : ℕ) : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → FinitenessOverClosure k K → Algebra.trdeg k K = n → GeneralType2 k K → HasNonzeroTaggedElement k K m
def computableLevelFromGrowth : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, GeneralTypeLogT d m) → ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → FinitenessOverClosure k K → GeneralType2 k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (inWidth D w) → ∃ l > 0, l ≤ C n m * μ ∧ HasNonzeroTaggedElement k K l
def ZeroEstimates : Prop := ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ n, ∀ m > 0, (∀ d < n, GeneralTypeLogT d m) → 0 < f n m ∧ GeneralTypeLogT n (f n m)
def fieldResultsFromLevelBounds : Prop := computableLevelFromGrowth → generalFieldLevelBound → ZeroEstimates
def uniformGeneralTypeBound : Prop := HasComputableWitness fun n m => 0 < m ∧ ForAllFieldExtensions fun k K _ _ _ => FinitenessOverClosure k K → Algebra.trdeg k K ≤ n → GeneralType2 k K → HasNonzeroTaggedElement k K m
def uniformBoundFromFieldResults : Prop := ZeroEstimates → uniformGeneralTypeBound
def tailControlledFromUniform : Prop := uniformGeneralTypeBound → RegularSubfieldCount → FiniteGeneralTypeEmbeddings → GeneralPosition2.MainResults3
def pointBoundsFromUniform : Prop := uniformGeneralTypeBound → UniformForSubfield → UniformComponentCover → Count2 → GeneralPosition2.PointBounds2
def heightsStatementFromUniform : Prop := uniformGeneralTypeBound → Hyperbolic2 → FunctionFieldHeightBound → NumberFieldHeightBound → GeneralPosition2.EffectiveMixedShimuraModelForm
theorem importedProjectiveLevelBound (tb : boundedVectorComparison) (hIteratedImprovement : iteratedSectionImprovement) (emb : boundedSectionSpan) (fix : integralFunctionsAlgebraic) (co : levelBoundFromInputs) (rc : irreducibleHasBoundedModel) (hFlatRep : boundedModelUltraproduct) (residueImage2 : uniformityOfBoundedModels) (hStep65 : modelGivesBlockCoordinates) (lc : complexLevelBoundFromModels) (hValChange : sectionsImplyWeightedSections) (lq : transferLevelBound) (cl : computableLevelFromGrowth) (st : fieldResultsFromLevelBounds)
    (le : uniformBoundFromFieldResults) : uniformGeneralTypeBound := le (st cl (lq hValChange (lc (residueImage2 rc hFlatRep) hStep65 (co tb hIteratedImprovement emb fix))))
end UniformPoints2
