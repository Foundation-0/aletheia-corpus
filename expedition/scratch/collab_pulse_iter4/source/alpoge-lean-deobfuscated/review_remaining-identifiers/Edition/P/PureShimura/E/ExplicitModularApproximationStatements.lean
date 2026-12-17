/- Reading edition
Defines explicit-exponent forms of approximation, decay, linear relation, height basis,
nonvanishing and pullback statements for quasiperiodic lift families, each coercing to its
existential counterpart.
-/

import P.PureShimura.M.ModularFunctionBoundStatements
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.P.PeriodMapEffectiveStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open Siegel2 (CoordinateFamily MatrixFamily EventuallyOnPositiveMultiples)
section
variable (D : Datum2) (y₀ : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (η : ℝ) (Γ : Subgroup (IntGL D.n)) (B T k : ℕ)
end
def liftFamilySchema (degree19 : ℕ) (Sₜ : PureShimuraBounds2.WeightedTensor.KernelTestBounds) (P : ℕ → ∀ D : Datum2, ℕ → (Fin 2 → SquareMatrix D.n ℚ) → Subgroup (IntGL D.n) → ℕ → (ℕ → QuasiperiodicLift D → Prop) → Prop) : Prop :=
  ∀ η > 0, uniformTransferStatementTop (degree19 := degree19) (Sₜ := (PureShimuraBounds2.WeightedTensor.Lower η).conj2 (Sₜ)) fun c D X y₀ t => ∀ Γ Y B, GradingRep D Γ Y → P c D (X + Y) t Γ B (ReducedPositionData D y₀ t η Γ B (B ^ c))
def approxByModularFormExplicit : Prop := liftFamilySchema (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 48)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → normBoundedBy D t B k f 1 → ∃ u, coefficientSpace D Γ 1 k u ∧
  (∀ y ∈ D.X, norm2 D k u y ≤ c) ∧ everyAtom D t B fun i l y => IsReduced2 D Z y → norm2 D k (u - f i l) y ≤ 1 / 2
theorem approxByModularFormExplicit.to_combined_input : approxByModularFormExplicit  → approxByModularForm  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance approxByModularFormExplicit.coe : Coe (approxByModularFormExplicit ) (approxByModularForm ) := ⟨approxByModularFormExplicit.to_combined_input⟩
def productApproxExpDecayExplicit : Prop := liftFamilySchema (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 56)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → normBoundedBy D t B k f 1 →
  coefficientSpace D Γ 1 k₀ u₀ → (∀ y ∈ D.X, norm2 D k₀ u₀ y ≤ 1) → ∃ v, coefficientSpace D Γ 1 (k₀ + k) v ∧
    normBoundedBy D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
theorem productApproxExpDecayExplicit.to_combined_input : productApproxExpDecayExplicit  → productApproxExpDecay  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance productApproxExpDecayExplicit.coe : Coe (productApproxExpDecayExplicit ) (productApproxExpDecay ) := ⟨productApproxExpDecayExplicit.to_combined_input⟩
def productApproxReduction : Prop := approxByModularFormExplicit → ModularFormTailDecay → productApproxExpDecayExplicit
def pointNormComparisonExplicit : Prop := uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 24)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.IsHolomorphicAtIdentity f → everyAtom D t B fun _ l x => (∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k f y ≤ 1) →
  IsReduced2 D Z x → ∃ y ∈ IsTrivialOn D (realSquareMatrix l), IsReduced2 D ((X + 2) ^ c) y ∧ norm2 D k f x ≤ (X + Z + 2) ^ (c * k) * norm2 D k f y
theorem pointNormComparisonExplicit.to_combined_input : pointNormComparisonExplicit  → pointNormComparison  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance pointNormComparisonExplicit.coe : Coe (pointNormComparisonExplicit ) (pointNormComparison ) := ⟨pointNormComparisonExplicit.to_combined_input⟩
def linearRelationOfSpanExplicit : Prop := liftFamilySchema (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 64)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X t Γ B T => ∀ k k₀ N (z : Vec2 D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → QuasiperiodicLift D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (coefficientSpace D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ normBoundedBy D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ everyAtom D t B fun i l y => ∑ j, a j * f j i l y = 0
theorem linearRelationOfSpanExplicit.to_combined_input : linearRelationOfSpanExplicit  → linearRelationOfSpan  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance linearRelationOfSpanExplicit.coe : Coe (linearRelationOfSpanExplicit ) (linearRelationOfSpan ) := ⟨linearRelationOfSpanExplicit.to_combined_input⟩
def vanishingCutoffAgreementExplicit : Prop := liftFamilySchema (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 72)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, coefficientSpace D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  IsNonvanishingForm2 D Γ w v ∧ everyAtom D t B fun i l y => v y ≠ 0 → u y = f i l y
theorem vanishingCutoffAgreementExplicit.to_combined_input : vanishingCutoffAgreementExplicit  → ModularApproximation  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance vanishingCutoffAgreementExplicit.coe : Coe (vanishingCutoffAgreementExplicit ) (ModularApproximation ) := ⟨vanishingCutoffAgreementExplicit.to_combined_input⟩
def boundedFieldConstructionExplicit : Prop := ∀ D₀ y₀ t₀, CoordStepRel D₀ y₀ t₀ → PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound D₀ y₀ t₀) (PureShimuraBounds2.WeightedTensor.affineLineGrading 80) PureShimuraBounds2.WeightedTensor.Condition fun (W : AuxiliaryBounds D₀ t₀) => ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound D₀ y₀ t₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 80) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound D₀ y₀ t₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 80) PureShimuraBounds2.WeightedTensor.Condition fun (q : ℚ) => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound D₀ y₀ t₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 80) PureShimuraBounds2.WeightedTensor.Lower fun (η : ℝ) => 0 < η ∧ ∀ D ι X t B, isIrreducibleDatum D → D.n ≤ n →
  AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → SquareMatrix D.n ℚ → SquareMatrix D.n ℚ)
    (r : Fin 2 → SquareMatrix D.n ℚ → Fin D.n → MatrixFamily g ℚ) (τ : Fin 2 → SquareMatrix D.n ℚ → Vec2 D.n ℝ → CoordinateFamily g),
    (∀ l T x, (∀ i, HasCompatibleGaloisLift D B (t i) (l i)) → nearTwistedFixedPoint D (reindexRat ι y₀) t η T l x →
      ∃ φ, IsBoundedIsogeny2 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, HasCompatibleGaloisLift D B (t i) l → neatCompatibleMonoid D B (α i l) ∧
      l * α i l = α i l * t i ∧ ApproximableFamily D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.level2 3, ∀ T y, reindexRat l y = y → IsReduced2 D T y →
        ∃ φ, IsBoundedIsogeny2 ((X + B + T + 2) ^ c) (τ i l y) (τ i (queryKey γ * l * queryKey γ⁻¹) (act2 γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        FixedLocusEmbedding D l H φ (reindexRat (α i l * ι) (W.c i)) → hasBoundedDenominator 1 φ → φ * ι' = α i l * ι * W.φ i → AdmissibleExtension (W.H i) H ι' B' B' → ExponentVector H ι' (W.s i) s →
        HasCompatibleGaloisLift H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          SeparatedByPoints D l (τ i l) D.level2 ((fun x => reindexRat φ x + reindexRat (α i l * ι) (W.c i)) '' IsTrivialOn H (realSquareMatrix l')) d
theorem boundedFieldConstructionExplicit.to_combined_input : boundedFieldConstructionExplicit  → boundedFieldConstruction  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance boundedFieldConstructionExplicit.coe : Coe (boundedFieldConstructionExplicit ) (boundedFieldConstruction ) := ⟨boundedFieldConstructionExplicit.to_combined_input⟩
def approximableRestrictionExplicit : Prop := ∀ q' : ℚ, forAllApproximableFamilies (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 40)) (Sₜ := PureShimuraBounds2.WeightedTensor.Condition q') fun c q D g l r τ B => ∀ l' (H : Datum2) φ z, IsTrivialOn D (realSquareMatrix l') ⊆ IsTrivialOn D (realSquareMatrix l) → D.EquivariantBasisChanges D l' → l' * l' = 1 →
  hasBoundedDenominator B l' → FixedLocusEmbedding D l' H φ z → hasBoundedDenominator 1 φ → φᵀ * killingMatrix2 D.L ℚ * φ = q' • killingMatrix2 H.L ℚ →
    ApproximableFamily (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (reindexRat φ x + z)) ((B + 2) ^ c) (q * q')
theorem approximableRestrictionExplicit.to_combined_input : approximableRestrictionExplicit  → approximableRestriction  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance approximableRestrictionExplicit.coe : Coe (approximableRestrictionExplicit ) (approximableRestriction ) := ⟨approximableRestrictionExplicit.to_combined_input⟩
def jacobianPowerRepresentationExplicit : Prop := ∀ n g, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 (PureShimuraBounds2.WeightedTensor.Condition g)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 48) PureShimuraBounds2.WeightedTensor.Condition fun N => N > 0 ∧ ∀ (D : Datum2) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → isIrreducibleDatum D → ApproximableFamily (g := g) D l r τ B q → D.IsHolomorphicAtIdentity 𝒥 →
  (∃ H φ z, FixedLocusEmbedding D l H φ z) → 0 < C → (∀ y ∈ IsTrivialOn D (realSquareMatrix l), ‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p = C * ((τ y).map im).det ^ b) → thetaChar D l τ (N * p) (N * b) (𝒥 ^ N)
theorem jacobianPowerRepresentationExplicit.to_combined_input : jacobianPowerRepresentationExplicit  → jacobianPowerRepresentation2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance jacobianPowerRepresentationExplicit.coe : Coe (jacobianPowerRepresentationExplicit ) (jacobianPowerRepresentation2 ) := ⟨jacobianPowerRepresentationExplicit.to_combined_input⟩
def subdatumConstructionExplicit : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, isIrreducibleDatum D₀ → D₀.EquivariantBasisChanges D₀ t₀ → t₀ * t₀ = 1 → FixedLocusEmbedding D₀ t₀ H₀ φ₀ c₀ → ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition H₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition φ₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 64) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition H₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition φ₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 64) PureShimuraBounds2.WeightedTensor.Condition fun (q' : ℚ) =>
  ∀ D ι X t B α l, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι (fun _ => t₀) (fun _ => t) → neatCompatibleMonoid D B α → l * α = α * t → ∃ H φ ι',
    FixedLocusEmbedding D l H φ (reindexRat (α * ι) c₀) ∧ hasBoundedDenominator 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ AdmissibleExtension H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * killingMatrix2 D.L ℚ * φ = q' • killingMatrix2 H.L ℚ ∧ D.EquivariantBasisChanges D l ∧ l * l = 1 ∧ hasBoundedDenominator ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, GradingRep D Γ Y → ∃ Γ', GradingRep H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, queryKey γ * l = l * queryKey γ → ∃ γ', queryKey γ * φ = φ * queryKey γ' ∧
      act2 γ (reindexRat (α * ι) c₀) = reindexRat (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, queryKey γ * φ = φ * queryKey γ' ∧ queryKey γ * l = l * queryKey γ) ∧
    ∀ y ∈ H.X, ∀ T, (SubFamily H T y → SubFamily D ((X + B + T + 2) ^ c) (reindexRat φ y + reindexRat (α * ι) c₀)) ∧
      (SubFamily D T (reindexRat φ y + reindexRat (α * ι) c₀) → SubFamily H ((X + B + T + 2) ^ c) y)
theorem subdatumConstructionExplicit.to_combined_input : subdatumConstructionExplicit  → subdatumConstruction  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance subdatumConstructionExplicit.coe : Coe (subdatumConstructionExplicit ) (subdatumConstruction ) := ⟨subdatumConstructionExplicit.to_combined_input⟩
def automorphyFactorPullbackExplicit : Prop := ∀ n (q' : ℚ), PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 (PureShimuraBounds2.WeightedTensor.Condition q')) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (p : ℕ) => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 (PureShimuraBounds2.WeightedTensor.Condition q')) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (q : ℕ) => 0 < p ∧ 0 < q ∧ ∀ (D H : Datum2) l φ z, D.n ≤ n → isIrreducibleDatum D → D.EquivariantBasisChanges D l → l * l = 1 →
  FixedLocusEmbedding D l H φ z → φᵀ * killingMatrix2 D.L ℚ * φ = q' • killingMatrix2 H.L ℚ → (∀ f', H.IsHolomorphicAtIdentity f' ↔ ∃ f, D.IsHolomorphicAtIdentity f ∧ ∀ y ∈ H.X, f' y = f (reindexRat φ y + z)) ∧
    ∃ j ∈ H.polynomialGrowthFunctions, (fun y => (j y)⁻¹) ∈ H.polynomialGrowthFunctions ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * blockMinGram H y ^ q = blockMinGram D (reindexRat φ y + z) ^ p ∧
      ∀ γ ∈ D.level2 3, ∀ γ', queryKey γ * φ = φ * queryKey γ' → queryKey γ * l = l * queryKey γ →
        j (act2 γ' y) * D.idx5 (domainActionMatrix D γ) (reindexRat φ y + z) ^ p = H.idx5 (domainActionMatrix H γ') y ^ q * j y
theorem automorphyFactorPullbackExplicit.to_combined_input : automorphyFactorPullbackExplicit  → automorphyFactorPullback  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance automorphyFactorPullbackExplicit.coe : Coe (automorphyFactorPullbackExplicit ) (automorphyFactorPullback ) := ⟨automorphyFactorPullbackExplicit.to_combined_input⟩
def boundedHeightBasisExplicit : Prop := uniformTransferStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 104)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) CoordStepRel PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound PureShimuraBounds2.WeightedTensor.Condition (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.IsAutomorphicForm M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ IsNonvanishingForm2 D (D.level2 M) w' v ∧ ∀ l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → v y ≠ 0 → z y ≠ 0 →
      HasBoundedRepresentative ((X + M + w + B + 2) ^ c) (z y)
theorem boundedHeightBasisExplicit.to_combined_input : boundedHeightBasisExplicit  → boundedHeightBasis  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance boundedHeightBasisExplicit.coe : Coe (boundedHeightBasisExplicit ) (boundedHeightBasis ) := ⟨boundedHeightBasisExplicit.to_combined_input⟩
def nonvanishingAtTranslateExplicit : Prop := uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 56)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X y₀ _ => ∀ Γ Y k v, GradingRep D Γ Y → IsNonvanishingForm2 D Γ k v → ∃ α, neatCompatibleMonoid D ((X + Y + k + 2) ^ c) α ∧ v (reindexRat α y₀) ≠ 0
theorem nonvanishingAtTranslateExplicit.to_combined_input : nonvanishingAtTranslateExplicit  → nonvanishingAtTranslate  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance nonvanishingAtTranslateExplicit.coe : Coe (nonvanishingAtTranslateExplicit ) (nonvanishingAtTranslate ) := ⟨nonvanishingAtTranslateExplicit.to_combined_input⟩
def cutOutWeightBoundExplicit : Prop := ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 24) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (D D' : Datum2) p (N : ℕ), D.n ≤ n → isIrreducibleDatum D → isIrreducibleDatum D' → AdmissibleExtension D' D p N N → |(killingMatrix2 D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : Vec2 D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.IsHolomorphicAtIdentity j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.IsAutomorphicForm M w f →
    D'.IsAutomorphicForm (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (reindexRat p y)) ∧ ∀ M w r (z : Vec2 D.n ℝ → Fin r → ℂ) Δ M' k f, CoordinateRankEmbedding D M w z Δ →
      0 < M' → D'.IsAutomorphicForm M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (reindexRat p y)
theorem cutOutWeightBoundExplicit.to_combined_input : cutOutWeightBoundExplicit  → ExistsBoundedModularForm  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance cutOutWeightBoundExplicit.coe : Coe (cutOutWeightBoundExplicit ) (ExistsBoundedModularForm ) := ⟨cutOutWeightBoundExplicit.to_combined_input⟩
end PureShimura2.ModularFunctionBounds
