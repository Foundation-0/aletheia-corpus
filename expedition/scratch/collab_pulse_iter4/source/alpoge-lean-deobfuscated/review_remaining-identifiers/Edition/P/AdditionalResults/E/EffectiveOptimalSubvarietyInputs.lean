/- Reading edition
Defines quantitative hypotheses linking theta coordinates, polynomial relations, point
counting, heights, and Lie algebra complexity to bounds for optimal subvarieties.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.AdditionalResults.H.HomogeneousEquationsAndPointCounting
import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements
import P.MixedShimura.U.UltraproductDerivationStatements

set_option autoImplicit false
noncomputable section
namespace ZilberPink3
open Siegel2 MixedShimura2 Matrix Complex MvPolynomial
open GrowthBounds (ScaleAtLeast65536 E slotDegree)
open MixedShimura2.Special2 (ComplexSubfield ht logRootDiscriminant2 LaurentPoly isInertConjugate coordinateRatio specializationData4 IsPlaneNorm analyticCurvesStayInSpecial DiagonalTorsion smallAdmissibleCorrespondence hasSmallSubSpecial depth4 thetaCharAtLevel)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def logT (k g M : ℕ) : Prop := 0 < M ∧ (E k (g + 65536)).factorial ∣ M
structure ThetaBoundsAndRelations (g M b : ℕ) : Prop where
  pure : GrowthBounds.HeightAlternativeHypotheses g M b ∧ GrowthBounds.heightOrSubspaceAlt g M b
  good : MixedShimura2.Good g M (1 / N.reduce2 g) (admissibleFamilies g M)
  low : ∀ τ : CoordinateFamily g, IsReduced3 (1 / N.reduce2 g) τ → ∀ y, Real.exp (-(b * (1 + imaginaryTrace τ))) ≤ ‖eval2 M τ y‖ ∧ ‖eval2 M τ y‖ ≤ b
  rel : ∀ (f : Option (AnalyticUniformization.archimedeanSum g) → LayeredIndex g M) (c : Fin (g + 2) → LayeredIndex g M), ∃ P : MvPolynomial (Option (AnalyticUniformization.archimedeanSum g) ⊕ Fin (g + 2)) ℤ,
    P ≠ 0 ∧ FrobeniusProjectiveFiltration.HasPermutationExpansion P b (2 ^ b) ∧ ∀ τ ∈ siegelProof g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
      aeval (Sum.elim (fun i => s * thetaConstantAtLevel M τ (f i)) fun j => s' * thetaCharAtLevel M τ (c j) z) P = 0
def UniformThetaBoundsAndRelations : Prop := ∀ g M, logT 6 g M → ThetaBoundsAndRelations g M (E 95 M)
def layeredSizeAtMost (g r M R : ℕ) : Prop := E 95 M ≤ R ∧ g + r ≤ R
def HasBoundedPresentation {M : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) (R : ℕ) : Prop :=
  layeredSizeAtMost g r M R ∧ D.n ≤ R ∧ (∀ i, (D.α i).degree ≤ R) ∧ SpannedByBounded 𝔲 R
def ForAllBoundedModels2 (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), AsympMonotone g r M 𝔲 → ℕ → Prop) : Prop :=
  ∀ g M, logT k g M → ∀ r 𝔲 D R, HasBoundedPresentation D R → P g r M 𝔲 D R

def RelationInput {ι : Type} [Fintype ι] (x : ι → ℂ) (d : ℕ) (t : ℝ) : Prop := ∃ (k : ComplexSubfield) (_ : NumberField k) (y : ι → k),
  Module.finrank ℚ k ≤ d ∧ (∀ i, (y i : ℂ) = x i) ∧ ht y ≤ t
def RankPresentation {μ κ : Type} (R : ℕ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) : Prop :=
  ∀ F ∈ 𝒢, FrobeniusProjectiveFiltration.HasPermutationExpansion F R (2 ^ R) ∧ ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k
def StepFiber {A μ κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) (a : μ → ℂ) : Set A :=
  {p ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim a (θ p)) F = 0}
def CoordinateRelationDegreeBound {A κ : Type} (θ : A → κ → ℂ) (w ω : ℕ) (W : Set A) : Prop := ∀ c : Fin (w + 2) → κ,
  ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ GrowthBounds.CoordDual Set.univ ω P ∧ ∀ p ∈ W, eval (θ p ∘ c) P = 0

def IsValuationCompatible {σ : Type} (R : ℕ) (S : σ → ℂ) (q : Ideal (MvPolynomial σ ℂ)) : Prop := q.IsPrime ∧ (∀ P ∈ q, eval S P = 0) ∧
  ∀ f : MvPolynomial σ ℤ, FrobeniusProjectiveFiltration.HasPermutationExpansion f R (2 ^ R) → aeval S f = 0 → map (Int.castRingHom ℂ) f ∈ q
def BoundedRelationPrimeExtension : Prop := ∀ (α β : Type) [Fintype α] [Fintype β] (R : ℕ), ScaleAtLeast65536 R → Fintype.card α ≤ R → Fintype.card β ≤ R →
  ∀ (a : α → ℂ) (b : β → ℂ) q', IsValuationCompatible (E 2 R) a q' → ∃ q, IsValuationCompatible R (Sum.elim a b) q ∧ ∀ P, rename Sum.inl P ∈ q ↔ P ∈ q'
def LinearDescentOfTrivialTorsionFiber : Prop := ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (R : ℕ), ScaleAtLeast65536 R → Fintype.card α ≤ R →
  Fintype.card β ≤ R → Fintype.card γ ≤ R → ∀ (a : α → ℂ) (b : β → ℂ) (e : γ → β) d (H : ℝ), RelationInput a d H →
  (∀ q, IsValuationCompatible R (Sum.elim a b) q → (∀ i, X (.inl i) - C (a i) ∈ q) → ∀ j, X (.inr (e j)) - C (b (e j)) ∈ q) →
    RelationInput (Sum.elim a (b ∘ e)) (E 4 R * d) (E 4 R * (H + 1))
def BoundedThetaChartEquations : Prop := ∀ g M, logT 6 g M → ∀ r R, layeredSizeAtMost g r M R → ∀ c₀ : PreservesUpper g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (PreservesUpper g r M)) ℤ),
  (∀ f ∈ 𝓔, FrobeniusProjectiveFiltration.HasPermutationExpansion f (E 9 R) (2 ^ E 9 R) ∧ ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.co M T c₀ ≠ 0 →
    aeval (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) (F.embed2 (MixedShimura2.co M) c₀ T)) f = 0) ∧
  ∀ x : PreservesUpper g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) x) f = 0) → IsAdapted (admissibleFamilies g M) x →
    ∃ T ∈ siegelBlockMatrices g r, MixedShimura2.co M T c₀ ≠ 0 ∧ F.embed2 (MixedShimura2.co M) c₀ T = x

def JordanSl2Decomposition (T : CoordinateFamily (g + r)) : Prop := T ∈ siegelBlockMatrices g r ∧ N.isSiegelReduced (tau2 T) ∧ (∀ i j, |lowerUnit T i j| ≤ 1) ∧ ∀ i j, |(hSignSq T i j).re| ≤ 1
def IsBoundedApproximation (b : ℕ) (T : CoordinateFamily (g + r)) : Prop := T ∈ siegelBlockMatrices g r ∧ ∃ T₀, JordanSl2Decomposition T₀ ∧ ∀ i j, ‖T i j - T₀ i j‖ ≤ 1 / b
def CountingToAnalyticCurve : Prop := ∀ g M, logT 6 g M → ∀ r R, layeredSizeAtMost g r M R → ∀ (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
  (S : Finset (CoordinateFamily (g + r))) (v : CoordinateFamily (g + r) → ι → ℤ) (f : β → MvPolynomial (PreservesUpper g r M) ℂ)
  (Q : L → MvPolynomial (ι ⊕ EuclideanPlane (g + r)) ℂ), 0 < e → 1 ≤ Y → (∀ k, GrowthBounds.CoordDual Set.univ δ (f k)) →
  (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, IsBoundedApproximation R p ∧ (∀ k, eval (MixedShimura2.co M p) (f k) = 0) ∧
    (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (pairEntry p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
  slotDegree (Fintype.card ι + 40) (δ + e + Fintype.card ι + E 9 R) * Y ^ (1 / (e : ℝ)) < S.card →
  ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → CoordinateFamily (g + r)) (d : ℂ → ι → ℂ), IsAdmissibleDisc2 T ∧ IsHolomorphicAtIdentity d ∧ T 0 = p ∧
    (d 0 = fun i => (v p' i : ℂ)) ∧ HasTranscendenceDegreeAtMost 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (MixedShimura2.co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (pairEntry (T t))) (Q l) = 0

def LiftedCountingEstimates : Prop := ForAllBoundedModels2 7 fun g r _ _ D R => ∀ (g₁ r₁ e : ℕ) V, g₁ ≤ g → r₁ ≤ r → 0 < e → e ≤ R →
  GrowthBounds.IsCutOutByHomogeneousEquations (siegelBlockMatrices g r) D.θ Set.univ R V → ∀ s ∈ siegelBlockMatrices g₁ r₁, ∀ (k N : ℕ) (S : Finset (CoordinateFamily (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (siegelBlockMatrices g r) D.coordForm (D.toFamily2 p) = k ∧ ∃ 𝔥, MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s p) ∧ SizeAtMost2 𝔥 N ∧
      ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T) → T ∈ D.toFamily2 p) →
    (∀ p ∈ S, ∀ q ∈ S, NonzeroScalarProportional (D.θ p) (D.θ q) → p = q) → E 30 R * (N : ℝ) ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, D.IsOptimalAt V p
def FiniteDegreeReductionBound : Prop := ForAllBoundedModels2 7 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), RankPresentation R 𝒢 →
  ∀ (k k₁ : ComplexSubfield) [NumberField k] [NumberField k₁] (a : Fin μ → k), ∀ T ∈ StepFiber (siegelBlockMatrices g r) D.θ 𝒢 fun i => (a i : ℂ),
    ∀ y (t : ℝ), Special2.seq2 M ∈ k → (∀ i, coordinateRatio (D.θ T) i ∈ k) → specializationData4 M T k₁ y → IsPlaneNorm M 𝔲 T →
      analyticCurvesStayInSpecial 𝔲 (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 fun i => (a i : ℂ)) T → LaurentPoly k (DiagonalTorsion M 𝔲 T) t →
      ht y ≤ E 30 R * (logRootDiscriminant2 k + t + Module.finrank ℚ k + ht a)
def HeightGapAlternative : Prop := ∀ g M, logT 8 g M → ∀ r R, layeredSizeAtMost g r M R → ∃ c ≤ E 130 R, ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, R ≤ R' → A ≤ R' →
  ∀ (𝔲 : Sub r) (T T' : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y y', depth4 𝔲 → specializationData4 M T k y → specializationData4 M T' k y' →
    (LaurentPoly k (isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T'))) (ht y / A + A ^ c) ∨ smallAdmissibleCorrespondence 𝔲 (A ^ c) T T') ∧
    (LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧
      (T' ∉ orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T) ∨ DiagonalTorsion M 𝔲 T' O)) (ht y / A + A ^ c) ∨ hasSmallSubSpecial 𝔲 (E 170 R') T')
def HeightControlledLieAlgebra : Prop := ∀ g M, logT 7 g M → ∀ r R, layeredSizeAtMost g r M R → ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, specializationData4 M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), MixedShimura2.IsAdmissibleExtension 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ MixedShimura2.partner T) ∧ SizeAtMost2 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
def levelFromHeightBound : Prop := ForAllBoundedModels2 7 fun g r _ _ D R => ∀ p ∈ siegelBlockMatrices g r, ∀ d (t : ℝ), RelationInput (coordinateRatio (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ E 45 R ∧ D.KernelTestBounds (D.toFamily2 p) N
def LiftedSourceBounds : Prop := ForAllBoundedModels2 8 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), RankPresentation R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a, RelationInput a d H → RelationInput (Sum.elim a (coordinateRatio (D.θ p))) d t →
    ¬ D.IsOptimalAt (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a) p → RelationInput (Sum.elim a (coordinateRatio (D.θ p))) d ((d + H + 2) ^ E 350 R) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : CoordinateFamily (g + r)) (𝔫 : Lie (g + r)), (∀ i, σ (a i) = a i) ∧ σ (seq2 M) = seq2 M ∧
        F.GaloisRelated (siegelBlockMatrices g r) D.θ σ p p' ∧ MixedShimura2.TorsionMatrixCompatibility 𝔫 p' ∧ modular_uniform_below_budget g 𝔲 ≤ 𝔫 ∧ MixedShimura2.lieLocus 𝔫 p' ⊆ MixedShimura2.lieLocus (specialHull 𝔲 p') p' ∧
        Module.finrank ℚ 𝔲 < MixedShimura2.hFinMod 𝔫 p' ∧ SizeAtMost2 𝔫 (E 350 R)
def HeightAlternativeFromEstimates : Prop := LiftedCountingEstimates → FiniteDegreeReductionBound → HeightGapAlternative → LiftedSourceBounds
def BoundedLieDecomposition : Prop := ∀ g M, logT 6 g M → ∀ r R, layeredSizeAtMost g r M R → ∀ (𝔲 : Sub r) (𝔫 : Lie (g + r)) T, MixedShimura2.TorsionMatrixCompatibility 𝔫 T → modular_uniform_below_budget g 𝔲 ≤ 𝔫 → SizeAtMost2 𝔫 R →
  ∃ (𝔮 𝔟 ambientLie : Lie (g + r)) (uPrime2 : Sub r) (D₁ : AsympMonotone g r M uPrime2) (γ : SubFamily (g + r)), MixedShimura2.IsAdmissibleExtension 𝔮 T ∧ modular_uniform_below_budget g 𝔲 ≤ 𝔟 ∧
    MixedShimura2.lieLocus 𝔟 T = MixedShimura2.lieLocus 𝔫 T ∧ AdmissibleLieDecomposition 𝔮 𝔟 ambientLie uPrime2 ∧ HasBoundedPresentation D₁ (E 20 R) ∧ FixesLowVectors γ ∧
    ∀ 𝔩 ∈ ({𝔮, 𝔟, ambientLie} : Set (Lie (g + r))), ∃ liePrime, HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime ∧ SpannedByBounded liePrime.toSubmodule (E 20 R)

def SpecialCountAndDegreeBounds : Prop := ForAllBoundedModels2 7 fun g r _ _ D R => ∀ N, {S | D.SpecialSet2 S ∧ D.KernelTestBounds S N}.ncard ≤ (N + 2) ^ E 30 R ∧
  ∀ S, D.SpecialSet2 S → D.KernelTestBounds S N → CoordinateRelationDegreeBound D.θ (F.dim (siegelBlockMatrices g r) D.coordForm S) ((N + 2) ^ E 30 R) S
def BoundedLieOrbitEquations : Prop := ∀ g M, logT 8 g M → ∀ r R, layeredSizeAtMost g r M R → ∀ (𝔥 : Lie (g + r)) T, MixedShimura2.IsAdmissibleExtension 𝔥 T → SizeAtMost2 𝔥 R →
  ∃ μ ≤ E 180 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ PreservesUpper g r M) ℤ)), RankPresentation (E 180 R) 𝒢 ∧
    RelationInput ρ (E 180 R) (E 180 R) ∧ orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔥 T) = StepFiber (siegelBlockMatrices g r) (MixedShimura2.co M) 𝒢 ρ
def BoundedLieCorrespondenceEquations : Prop := ∀ g M, logT 9 g M → ∀ r R, layeredSizeAtMost g r M R → ∀ (𝔮 𝔟 ambientLie : Lie (g + r)) uPrime2 (γ : SubFamily (g + r)) a,
  AdmissibleLieDecomposition 𝔮 𝔟 ambientLie uPrime2 → MixedShimura2.IsAdmissibleExtension 𝔮 a → FixesLowVectors γ →
  (∀ 𝔩 ∈ ({𝔮, 𝔟, ambientLie} : Set (Lie (g + r))), ∃ liePrime, HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime ∧ SpannedByBounded liePrime.toSubmodule R) →
  ∃ μ ≤ E 190 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ PreservesUpper g r M × PreservesUpper g r M) ℤ)), RankPresentation (E 190 R) 𝒢 ∧
    RelationInput ρ (E 190 R) (E 190 R) ∧ ∀ p ∈ siegelBlockMatrices g r, ∀ p' ∈ siegelBlockMatrices g r,
      (∀ F ∈ 𝒢, aeval (Sum.elim ρ fun k : PreservesUpper g r M × PreservesUpper g r M => MixedShimura2.co M p k.1 * MixedShimura2.co M p' k.2) F = 0) ↔ ∃ δ ∈ degree_closure_realization g r M, ∃ δ' ∈ degree_closure_realization g r M,
        MixedShimura2.IsAdmissibleExtension 𝔮 (act2 δ.1 p) ∧ MixedShimura2.IsAdmissibleExtension ambientLie (act2 δ'.1 p') ∧ act2 δ'.1 p' ∈ MixedShimura2.lieLocus 𝔟 (act2 δ.1 p)

section
variable {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (SpecialSet2 : Set A → Prop) (sp : A → Set A) (KernelTestBounds : Set A → ℕ → Prop)
def PolynomialKernelTestBound (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), RankPresentation R 𝒢 → ∀ a d (H : ℝ), RelationInput a d H →
  ∀ p ∈ StepFiber X θ 𝒢 a, (∀ i, IsAlgebraic ℚ (coordinateRatio (θ p) i)) → ¬ F.IsOptimalAt X θ sp (StepFiber X θ 𝒢 a) p →
    ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ c ∧ KernelTestBounds (sp p) N
def OptimalSubvarietyBounds2 (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), RankPresentation R 𝒢 → ∀ a d (H : ℝ), RelationInput a d H →
  ∃ ω : ℕ, (ω : ℝ) ≤ (d + H + 2) ^ c ∧ {W | F.Optimal2 X (F.coordForm θ) SpecialSet2 (StepFiber X θ 𝒢 a) W}.Finite ∧
    {W | F.Optimal2 X (F.coordForm θ) SpecialSet2 (StepFiber X θ 𝒢 a) W}.ncard ≤ ω ∧ ∀ W, F.Optimal2 X (F.coordForm θ) SpecialSet2 (StepFiber X θ 𝒢 a) W →
      CoordinateRelationDegreeBound θ (F.dim X (F.coordForm θ) W) ω W ∧ ∃ S, IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S ∧ KernelTestBounds S ω
end
def FinitenessFromHeightBounds : Prop := ForAllBoundedModels2 9 fun g r _ _ D R => PolynomialKernelTestBound (siegelBlockMatrices g r) D.θ D.toFamily2 D.KernelTestBounds R (E (600 * ((g + r) ^ 2 + 2)) R)
def PointBoundsFromAuxiliaryInputs : Prop := BoundedRelationPrimeExtension → LinearDescentOfTrivialTorsionFiber → BoundedThetaChartEquations → LiftedCountingEstimates → levelFromHeightBound → LiftedSourceBounds → BoundedLieDecomposition → BoundedLieCorrespondenceEquations → FinitenessFromHeightBounds
def BoundedFormProperty : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 SpecialSet2 sp KernelTestBounds ζ (R c : ℕ), F.ImportedModel X θ 𝒯 →
  F.Spec X θ SpecialSet2 sp KernelTestBounds ζ → ScaleAtLeast65536 R → Fintype.card κ ≤ R → R ≤ c → KernelTestBounds X c → (∀ S, SpecialSet2 S → ∃ N, KernelTestBounds S N) →
  (∀ S N N', N ≤ N' → KernelTestBounds S N → KernelTestBounds S N') → (∀ N, {S | SpecialSet2 S ∧ KernelTestBounds S N}.ncard ≤ (N + 2) ^ c ∧
    ∀ S, SpecialSet2 S → KernelTestBounds S N → CoordinateRelationDegreeBound θ (F.dim X (F.coordForm θ) S) ((N + 2) ^ c) S) →
  PolynomialKernelTestBound X θ sp KernelTestBounds (E 1 R) c → OptimalSubvarietyBounds2 X θ SpecialSet2 KernelTestBounds R (E 3 c)
def LiftedFinitenessCount : Prop := ForAllBoundedModels2 9 fun g r _ _ D R => OptimalSubvarietyBounds2 (siegelBlockMatrices g r) D.θ D.SpecialSet2 D.KernelTestBounds R (E (600 * ((g + r) ^ 2 + 3)) R)

end ZilberPink3
