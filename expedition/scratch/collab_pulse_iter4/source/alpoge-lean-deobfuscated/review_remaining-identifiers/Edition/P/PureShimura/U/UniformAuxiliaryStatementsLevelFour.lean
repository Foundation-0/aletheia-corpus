/- Reading edition
Defines uniform-constant statement templates over Lie data of bounded discriminant and
states core auxiliary claims. These cover rational approximation, small fixed points, tail
decay, peak sections, dimension bounds and polynomial matrix square roots.
-/

import P.PureShimura.Z.ZilberPinkSubdatumAndModularFormStatements
import P.SpecialPoints.B.BoundedWitnessBlocksForData
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex MvPolynomial
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix)
section
variable (D : Datum2)
variable {D} {m k : ℕ} (ρ : Fin D.n → SquareMatrix m ℚ) (ψ a : SquareMatrix m ℚ)
end
section
variable (D : Datum2)
end
def uniformTransferStatement (degree19 : ℕ) (Sₜ : PureShimuraBounds2.WeightedTensor.KernelTestBounds) (R : ∀ D : Datum2, Vec2 D.n ℝ → (Fin 2 → SquareMatrix D.n ℚ) → Prop) (Z : ∀ D : Datum2, Vec2 D.n ℝ → (Fin 2 → SquareMatrix D.n ℚ) → PureShimuraBounds2.WeightedTensor.KernelTestBounds) {T : Type} (μ : T → PureShimuraBounds2.WeightedTensor.KernelTestBounds) (Q : T → Prop)
    (P : ℕ → T → ∀ D : Datum2, ℕ → Vec2 D.n ℝ → (Fin 2 → SquareMatrix D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector ((Z D₀ y₀ t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 (Sₜ))) degree19 PureShimuraBounds2.WeightedTensor.Condition fun c => PureShimuraBounds2.WeightedTensor.ExponentVector ((Z D₀ y₀ t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 (Sₜ))) degree19 μ fun τ => Q τ ∧
  ∀ D ι X t, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → P c τ D X (reindexRat ι y₀) t
abbrev uniformTransferStatementTop (degree19 : ℕ) (Sₜ : PureShimuraBounds2.WeightedTensor.KernelTestBounds) (P : ℕ → ∀ D : Datum2, ℕ → Vec2 D.n ℝ → (Fin 2 → SquareMatrix D.n ℚ) → Prop) : Prop :=
  uniformTransferStatement (degree19 := degree19) (Sₜ := Sₜ) CutOutInWeight2 PureShimuraBounds2.WeightedTensor.transport2 (fun _ => .top) (fun _ : Unit => True) fun c _ => P c
def uniformDiscriminantStatement (degree19 : ℕ) (Sₜ : PureShimuraBounds2.WeightedTensor.KernelTestBounds) (P : ℕ → Datum2 → ℕ → Prop) : Prop := ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 (Sₜ)) degree19 PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (D : Datum2) (X : ℕ), D.n ≤ n → isIrreducibleDatum D → |(killingMatrix2 D.L ℤ).det| ≤ X → P c D X
def BoundedRationalFrameApprox : Prop := uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 40)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X y₀ _ => ∀ Z, ∀ h ∈ FrameworkConditions D, IsReduced2 D Z (h *ᵥ y₀) → ∃ α, neatCompatibleMonoid D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * hPolar D (h *ᵥ y₀) ((realSquareMatrix α - h) *ᵥ v) ≤ hPolar D y₀ v
theorem BoundedRationalFrameApprox.to_combined_input : BoundedRationalFrameApprox  → pairReduction  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance BoundedRationalFrameApprox.coe : Coe (BoundedRationalFrameApprox ) (pairReduction ) := ⟨BoundedRationalFrameApprox.to_combined_input⟩
def SmallFixedPointApprox : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 32)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ (B : ℕ) (l : Fin 2 → SquareMatrix D.n ℚ) x, 0 < B → (∀ i, D.EquivariantBasisChanges D (l i) ∧ hasBoundedDenominator B (l i) ∧
  reindexRat (l i) x = x) → IsReduced2 D B x → ∃ x', SubFamily D ((X + B + 2) ^ c) x' ∧ approxClosure D (1 / B) x' x ∧ ∀ i, reindexRat (l i) x' = x'
theorem SmallFixedPointApprox.to_combined_input : SmallFixedPointApprox  → fixedPointRationalApprox  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance SmallFixedPointApprox.coe : Coe (SmallFixedPointApprox ) (fixedPointRationalApprox ) := ⟨SmallFixedPointApprox.to_combined_input⟩
def BoundedFixedPointRepresentatives : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 24)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ Γ Y B, GradingRep D Γ Y → ∃ s : Finset (SquareMatrix D.n ℚ × Vec2 D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.EquivariantBasisChanges D l → hasBoundedDenominator B l → reindexRat l x = x → IsReduced2 D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * queryKey γ = queryKey γ * l ∧ reindexRat p.1 p.2 = p.2 ∧
    approxClosure D (1 / B) p.2 (act2 γ x)
theorem BoundedFixedPointRepresentatives.to_combined_input : BoundedFixedPointRepresentatives  → SmallPointGapAndCounting  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance BoundedFixedPointRepresentatives.coe : Coe (BoundedFixedPointRepresentatives ) (SmallPointGapAndCounting ) := ⟨BoundedFixedPointRepresentatives.to_combined_input⟩
def ModularFormTailDecay : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 32)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ Γ Y l (B k κ : ℕ) f, GradingRep D Γ Y → D.EquivariantBasisChanges D l → l * l = 1 → hasBoundedDenominator B l → 0 < k → coefficientSpace D Γ l k f →
  (∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k f y ≤ 1) → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ¬ IsReduced2 D ((X + Y + B + k + κ + 2) ^ c) y → norm2 D k f y ≤ Real.exp (-κ)
theorem ModularFormTailDecay.to_combined_input : ModularFormTailDecay  → boundedQuotientFamily  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance ModularFormTailDecay.coe : Coe (ModularFormTailDecay ) (boundedQuotientFamily ) := ⟨ModularFormTailDecay.to_combined_input⟩
def PeakSectionApprox : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 32)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : Vec2 D.n ℂ →L[ℂ] ℂ), IsReduced2 D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.twistedKillingForm y).map ofReal *ᵥ v‖) → ∃ f, D.IsAutomorphicForm 3 k f ∧ (∀ x ∈ D.X, norm2 D k f x ≤ c) ∧
    ∀ x, approxClosure D (1 / k) x y → ‖f x * D.idx5 (EntrywiseAnalyticAt.tensor2 D y) x ^ k / √(EntrywiseAnalyticAt.blockMinGram D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
theorem PeakSectionApprox.to_combined_input : PeakSectionApprox  → LocalApproximation  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance PeakSectionApprox.coe : Coe (PeakSectionApprox ) (LocalApproximation ) := ⟨PeakSectionApprox.to_combined_input⟩
def BoundedWeightDominatingSections : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 40)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : Vec2 D.n ℝ → Fin r → ℂ,
  (∀ i, D.IsAutomorphicForm M w (z · i)) ∧ ∀ k f, D.IsAutomorphicForm M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
theorem BoundedWeightDominatingSections.to_combined_input : BoundedWeightDominatingSections  → finiteCover  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance BoundedWeightDominatingSections.coe : Coe (BoundedWeightDominatingSections ) (finiteCover ) := ⟨BoundedWeightDominatingSections.to_combined_input⟩
def SectionInterpolationVanishing : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 16)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D _ => ∀ M w (s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.IsAutomorphicForm M w (s · i)) →
  (∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.IsHolomorphicAtIdentity g → ∃ f, D.IsAutomorphicForm M k f ∧ Control D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → directionalDeriv D v f y = directionalDeriv D v g y) ∧
    ∀ x ∈ D.X, Siegel2.NonzeroScalarProportional (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.level2 M, x = act2 γ y
theorem SectionInterpolationVanishing.to_combined_input : SectionInterpolationVanishing  → DerivationFromBoundedRelations  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance SectionInterpolationVanishing.coe : Coe (SectionInterpolationVanishing ) (DerivationFromBoundedRelations ) := ⟨SectionInterpolationVanishing.to_combined_input⟩
def InvariantFormDimensionBound : Prop := ∀ D₀, isIrreducibleDatum D₀ → ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 48) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ D ι X Γ Y k j (f : Fin j → Vec2 D.n ℝ → ℂ), isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X →
  GradingRep D Γ Y → (∀ i, coefficientSpace D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ domainComplexDimension D
theorem InvariantFormDimensionBound.to_combined_input : InvariantFormDimensionBound  → coordinateDependenceTransfer  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance InvariantFormDimensionBound.coe : Coe (InvariantFormDimensionBound ) (coordinateDependenceTransfer ) := ⟨InvariantFormDimensionBound.to_combined_input⟩
def BoundedCoordinateEmbedding : Prop := ∀ w₀, 0 < w₀ → uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 56)) (Sₜ := PureShimuraBounds2.WeightedTensor.Condition w₀) fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : Vec2 D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.IsAutomorphicForm M w) z → CoordinateRankEmbedding D M w z ((X + M + 2) ^ c)
theorem BoundedCoordinateEmbedding.to_combined_input : BoundedCoordinateEmbedding  → boundedSectionSpan  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance BoundedCoordinateEmbedding.coe : Coe (BoundedCoordinateEmbedding ) (boundedSectionSpan ) := ⟨BoundedCoordinateEmbedding.to_combined_input⟩
def GaloisPointVanishingCriterion : Prop := uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 56)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X _ t => ∀ Γ Y k B f, GradingRep D Γ Y → (X + Y + k + 2) ^ c ≤ B → coefficientSpace D Γ 1 k f →
  (∀ l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
theorem GaloisPointVanishingCriterion.to_combined_input : GaloisPointVanishingCriterion  → boundedPointVanishingCriterion  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance GaloisPointVanishingCriterion.coe : Coe (GaloisPointVanishingCriterion ) (boundedPointVanishingCriterion ) := ⟨GaloisPointVanishingCriterion.to_combined_input⟩
def SmallPointVanishingCriterion : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 56)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ Γ Y k f, GradingRep D Γ Y → coefficientSpace D Γ 1 k f → (∀ y, SubFamily D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
theorem SmallPointVanishingCriterion.to_combined_input : SmallPointVanishingCriterion  → vanishingAtSmallPointsCriterion  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance SmallPointVanishingCriterion.coe : Coe (SmallPointVanishingCriterion ) (vanishingAtSmallPointsCriterion ) := ⟨SmallPointVanishingCriterion.to_combined_input⟩
def PolynomialMatrixSquareRoot : Prop := ∀ m, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition m) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition m) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (r : ℕ) => 0 < r ∧ ∀ (β : SquareMatrix m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : SquareMatrix r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
theorem PolynomialMatrixSquareRoot.to_combined_input : PolynomialMatrixSquareRoot  → polynomialMatrixSquareRoot  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance PolynomialMatrixSquareRoot.coe : Coe (PolynomialMatrixSquareRoot ) (polynomialMatrixSquareRoot ) := ⟨PolynomialMatrixSquareRoot.to_combined_input⟩
def UniformDescentOfSections : Prop := ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 48) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (D D' : Datum2) (X : ℕ), D.n ≤ n → isIrreducibleDatum D → isIrreducibleDatum D' → |(killingMatrix2 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : Datum2, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, AdmissibleExtension D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.EquivariantBasisChanges D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, isIrreducibleDatum p.1 ∧ p.1.n = D.n ∧ AdmissibleExtension D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, ExponentVector p.1 p.2 t' t → HasCompatibleGaloisLift D' B (t' 0) l' →
      reindexRat l' y = y → SubFamily D' B y → ∃ l, HasCompatibleGaloisLift p.1 ((X + B + 2) ^ c) (t 0) l ∧ reindexRat l (reindexRat p.2 y) = reindexRat p.2 y ∧
        SubFamily p.1 ((X + B + 2) ^ c) (reindexRat p.2 y)) ∧ ∃ j, D'.IsHolomorphicAtIdentity j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, CoordinateRankEmbedding p.1 M w z Δ →
        (∀ i, D'.IsAutomorphicForm M (e * w) fun y => j y ^ w * z (reindexRat p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.IsAutomorphicForm M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (reindexRat p.2 y)
theorem UniformDescentOfSections.to_combined_input : UniformDescentOfSections  → embeddingFactorizationBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance UniformDescentOfSections.coe : Coe (UniformDescentOfSections ) (embeddingFactorizationBound ) := ⟨UniformDescentOfSections.to_combined_input⟩
end PureShimura2.SubdataAndModularForms
