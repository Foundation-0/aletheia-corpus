/- Reading edition
Defines the admissibility data, explicit numeric budgets and the chain of intermediate
propositions leading to a linear bound on place sums of logarithmic Jacobian minors, with
an exceptional alternative.
-/

import P.Arithmetic.T.TangentHeightFromConjugateRootBounds
import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
import P.Vojta.V.VolumeExcessRankDescent
import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds
import P.Vojta.E.EffectiveTangentAndRadicalBoundTargets

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField Module Matrix Height ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.PolyNorms (Small2)
open StatementData (expTower)
open Fintype (card)

def LogMinorDiscrBound {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (x : ι → F) (V : σ → ι → F) (c : ℝ) :
    Prop := ∀ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι), (∀ w, tangentLogMinor x V (a w) ≠ 0) →
  (∀ w, tangentLogMinor x V (b w) ≠ 0) → placeLogSum (tangentLogMinor x V) (fun I s => x (I s)) a b ≤ Real.log |(discr F : ℝ)| + c

def isAdmissibleTangentData (a β : ℕ) {F σ : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] {r : ℕ}
    (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) (V : σ → σ ⊕ Fin r → F) : Prop :=
  card σ + finrank ℚ F ≤ a ∧ r ≤ 2 ^ β ∧ (∀ l, Bounded2 (2 ^ β) (R l)) ∧ (∀ l, x l ≠ 0) ∧ IsTangentData (off_lines_criterion R) x V

def minpolyCoeffCoord {F σ ν : Type} [Field F] [NumberField F] (x : σ ⊕ ν → F) (k : σ × Fin (finrank ℚ F)) : ℚ :=
  (minpoly ℚ (x (.inl k.1))).coeff k.2

def baseBudget (a β : ℕ) : ℕ := 2 ^ ((a + 11) ^ 163 * (β + 1))

def towerBudget (a β : ℕ) : ℕ := elimSizeBound 0 (baseBudget a β) ^ 4

def depth (a β : ℕ) : ℕ := endpointCutWeight (towerBudget a β) 9 * convolveMatrix (a ^ 2 + 1) (towerBudget a β)

def heightThreshold6 (a β : ℕ) : ℕ := depth a β ^ (2 * a ^ 2 + 2) * towerBudget a β

def PolynomialEvalHeightBound2 : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : MvPolynomial γ ℤ) (y : γ → ℚ), Bounded2 g P →
  logHeight₁ (aeval y P) ≤ g * (1 + ∑ k, logHeight₁ (y k))

def RealizabilityTransfer : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.Extension3 𝒢') (a X L k : ℕ),
  Function.Surjective ε.e → 𝒢.Admissible4 a X L k → 𝒢'.Admissible4 a X L k

def NonexceptionalLiftExists : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β a' X L r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  isAdmissibleTangentData a β R x V → baseBudget a β ≤ a' → 𝒢.s ≤ a' → a' ≤ L → 2 ≤ X →
  (∀ k, 𝒢.weightedSimplex X L (c k) ∧ 𝒢.z.val (c k) = minpolyCoeffCoord x k) →
    ∃ (𝒢' : Germ F) (ε : 𝒢.Extension3 𝒢') (ξ : σ ⊕ Fin r → 𝒢'.K), Function.Surjective ε.e ∧
      𝒢'.NonexceptionalSUnitValuationBound (baseBudget a β) X (L + endpointCutWeight a' 1) ξ ∧ 𝒢'.z.val ∘ ξ = x ∧ (∀ l, aeval ξ (off_lines_criterion R l) = 0) ∧
        BoundedAlgebraicRelation (baseBudget a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ

def RowDenominatorBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι μ β : Type) [Fintype μ] [Fintype β]
  (n M s : ℕ) (Λ : ℝ) (ξ : ι → 𝒢.K) (f : μ → 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (y : μ → ℚ) (U : Matrix β μ ℚ)
  (C : Matrix (Fin s) β ℚ), 2 ≤ M → 𝒢.canTransfer n M ξ f (Fin.elim0 : Fin 0 → _) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.derivationEvalMatrix u f = U.map Rat.cast → (∀ w i, WittCoeffFiltrationBound2 w (Real.exp Λ) y ((C * U) i)) →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      TangentRowPlaceBounds N (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) (C.map Rat.cast * 𝒢.derivationEvalMatrix u ξ)

def TriangularEliminationExists : Prop := ∀ (F σ ν : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (𝒢 : Germ F) (a X L : ℕ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (ξ : σ ⊕ ν → 𝒢.K) (V : Matrix σ (σ ⊕ ν) F), 𝒢.Admissible4 a X L 3 →
  card σ ≤ a → (∀ l, 𝒢.weightedSimplex X L (ξ l)) → (∀ i, aeval ξ (ρ i) = 0) → IsTangentData ρ (𝒢.z.val ∘ ξ) V →
    ∃ (s : ℕ) (e : Fin s ↪ σ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (A : Matrix (Fin s) (σ ⊕ ν) F)
      (N : Matrix (Fin 𝒢.s) (Fin s) F), AlgebraicIndependent ℚ (ξ ∘ .inl ∘ e) ∧ 𝒢.derivationEvalMatrix 𝒢.D ξ = N * A ∧ N.rank = s ∧
      A = A.submatrix id .inl * V ∧ A.submatrix id (.inl ∘ e) = 1 ∧ ∀ i ∉ Set.range e,
        let c : Option (Fin s) → σ ⊕ ν := fun o => .inl (o.elim i e)
        let x := 𝒢.z.val ∘ ξ
        Small2 X (size (L + endpointCutWeight a 2)) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
          ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0

def SpecializationDenominatorBound : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (J : ℝ)
  (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.Extension3 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K),
  card σ + finrank ℚ F ≤ a → 𝒢.StronglyAdmissible (towerBudget a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.weightedSimplex X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) → Function.Surjective ε.e →
  𝒢'.NonexceptionalSUnitValuationBound (baseBudget a β) X (L + endpointCutWeight (towerBudget a β) 1) ξ →
  BoundedAlgebraicRelation (baseBudget a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ e : Matrix (Fin 𝒢'.s) (Fin 𝒢'.s) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin 𝒢'.s), ∃ N : ℕ,
      0 < N ∧ Real.log N ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
        TangentRowPlaceBounds N (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) (e.submatrix I id * 𝒢'.derivationEvalMatrix 𝒢'.D ξ)

def ExceptionalOrPlaceSumBound : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β X L r : ℕ) (J : ℝ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  isAdmissibleTangentData a β R x V → 𝒢.StronglyAdmissible (towerBudget a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.weightedSimplex X L (c k) ∧ 𝒢.z.val (c k) = minpolyCoeffCoord x k ∧ logHeight₁ (minpolyCoeffCoord x k) ≤ 2 * J) →
    Exceptional2 (2 ^ size (depth a β * L)) (x ∘ .inl) ∨ LogMinorDiscrBound x V (J / 2 ^ β)

def LargeHeightDichotomy : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, isAdmissibleTangentData a β R x V →
  (2 ^ size (heightThreshold6 a β) : ℕ) ≤ ∑ i, logHeight₁ (x (.inl i)) →
    Exceptional2 (2 ^ size (heightThreshold6 a β)) (x ∘ .inl) ∨ LogMinorDiscrBound x V ((∑ i, logHeight₁ (x (.inl i))) / 2 ^ β)

def PlaceSumBoundLinear : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, isAdmissibleTangentData a β R x V →
    LogMinorDiscrBound x V (baseBudget a β * (1 + ∑ i, logHeight₁ (x (.inl i))))

def WeightSizeBound : Prop := ∀ a β, baseBudget a β * (1 + 2 ^ size (heightThreshold6 a β)) ≤ tangentMinorTowerBound a β

def LiftAssemblyStatement : Prop := GrowthIterationProperties → PolynomialBoundProperties → (∀ a, boundedAlgebraicRelation a (baseGrowth a)^[81]) → GermEmbeddingBase → GermPointExtension →
  NonexceptionalLiftExists
def RowDenominatorAssembly : Prop := AbcCriteria.Compatibility.FinitePlaceRamificationDiscriminantBounds → One.PadicCorrectionRowReduction → RationalLogTangentMatrixBounds → RowDenominatorBound
def TriangularEliminationAssembly : Prop := GermBasicProperties → PerturbationStabilityStatement → HasTranscendenceBound → TriangularEliminationExists
def SpecializationDenominatorAssembly : Prop := GermBasicProperties → GermEmbeddingBase → RankDescentGrowthBounds → PolynomialEvalHeightBound2 → RealizabilityTransfer → GermLogDerivTransferStatement → GermRowTransformBound →
  RowDenominatorBound → SpecializationDenominatorBound
def ExceptionalDichotomyAssembly : Prop := PolynomialBoundProperties → GermBasicProperties → RankDescentGrowthBounds → RealizabilityTransfer → NonexceptionalLiftExists → SpecializationDenominatorBound → TriangularEliminationExists → TangentComplementTrichotomy →
  HasDeterminantBound → ExceptionalOrPlaceSumBound
def IteratedExceptionalBound : Prop := Main7.Compatibility.MinpolyCoefficientHeightBound → GermBasicProperties → GermEmbeddingBase → RankDescentGrowthBounds → RationalExtensionExistence → ExceptionalOrPlaceSumBound →
  LargeHeightDichotomy
def PlaceSumLinearAssembly : Prop := GrowthIterationProperties → PolynomialBoundProperties → SmallHeight.PlaceLogJacobianBound → holdsAfterForwardStep QuotientHeightBound → holdsAfterForwardStep TangentUniquenessAndQuotientBounds →
  holdsAfterForwardStep Lang2.ImplicitDerivativeHeightBound → PlaceSumBoundLinear
def BudgetComparisonAssembly : Prop := RankDescentGrowthBounds → WeightSizeBound
def FinalBoundAssembly : Prop := LargeHeightDichotomy → PlaceSumBoundLinear → WeightSizeBound → ExplicitTangentMinorEstimate

end ArithmeticCore.V.AtlasAssembly
