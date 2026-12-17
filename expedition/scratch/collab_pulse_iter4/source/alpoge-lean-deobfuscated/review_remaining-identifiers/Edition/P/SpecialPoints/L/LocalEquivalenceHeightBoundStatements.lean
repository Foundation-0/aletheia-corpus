/- Reading edition
Defines Galois stability of cone sets and counting bounds between congruence levels, then
states the transfer, descent, counting and closure inputs assembled into the height bound
argument.
-/

import P.SpecialPoints.P.PeriodRepresentationCountingBounds
import P.SpecialPoints.T.ThetaCoordinateTransferCriteria
import P.SpecialPoints.Z.ZilberPinkReductionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FinitenessProof
open PureShimura2 PureShimura2.Datum2 MvPolynomial Closure3
open Siegel2 (NonzeroScalarProportional)
open GrowthBounds (IsCutOutByHomogeneousEquations)

section
variable (D : Datum2) {r : ℕ} (θ' : Fin r → Frame2 D.L D.y₀ → ℂ)
def IsGaloisInvariantConeFamily (K : Set ℂ) (U : Set (Vec2 D.n ℝ)) : Prop := ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ U, ∃ y' ∈ U,
  (σ ∘ ·) '' cone2 D.L D.y₀ θ' {y} = cone2 D.L D.y₀ θ' {y'}
def congruenceCountingBound (M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop := ∀ Λ, D.level2 M ≤ Λ → Λ ≤ D.level2 1 → ∀ U (w d e : ℕ) (K : IntermediateField ℚ ℂ),
  0 < e → FinitelyGeneratedOfDegree2 d K → CutOutInWeight2 D.L D.y₀ Λ w U → IsGaloisInvariantConeFamily D θ' K U → FewOptimal2 D.L D.y₀ Λ θ' K (C w e * (d : ℝ) ^ (1 / (e : ℝ))) ((C w 1 * d : ℝ) ^ κ) U
end
def ProjectiveDescentOverCountableField : Prop := ∀ (B κ : Type) (X : Set B) (θ : B → κ → ℂ) (K : Subfield ℂ) δ V, Countable K → IsCutOutByHomogeneousEquations X θ Set.univ δ V →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, NonzeroScalarProportional (σ ∘ θ y) (θ y')) → IsCutOutByHomogeneousEquations X θ K δ V
def scaledIntegralityTransitivity : Prop := ForAllThetaBases fun D M κ _ θ => ∀ r θ' Θ k l a (ξ : ℂ) b C auxBound13, ThetaCoordinateChange D (r := r) θ θ' Θ k l a → 16 ≤ b → Fintype.card κ ≤ b → r ≤ b →
  k ≤ b → flagWeightsSatisfy b ξ → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ξ}) →
  (∀ σ : ℂ ≃+* ℂ, σ ξ = ξ → ∀ y ∈ D.X, ∃ y' ∈ D.X, NonzeroScalarProportional (σ ∘ θ y) (θ y')) → optimalSubvarietyCoordinateBounds D M θ ξ C auxBound13 →
    congruenceCountingBound D θ' M (fun w e => slotDegree 3 b * (C w (b * e) + C w 1 + 1) ^ b) auxBound13
def FrobeniusGradingExists : Prop := ∀ (D : Datum2) M s r θ' ζ b₀ b C C' κ, 0 < M → 3 ∣ M → ImportedModel D.L D.y₀ (r := r) θ' M s ζ → congruenceGeneration D 1 b₀ →
  (s * M ^ D.n ^ 2).factorial + 2 ^ s * s + (D.n * b₀ + D.n + 1) ^ (s + 1) ≤ b → 0 < κ → congruenceCountingBound D θ' M C κ →
  (∀ δ e, b ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e) → uniformCountingBound D.L D.y₀ θ' M s ζ C' κ
def projectiveModelCountingStatement : Prop := ∀ (D : Datum2) (κ : Type) [Fintype κ] r θ θ' Θ k l a b S, ThetaCoordinateChange D (κ := κ) (r := r) θ θ' Θ k l a → ScaleAtLeast65536 b → Fintype.card κ ≤ b →
  r ≤ b → l ≤ b → (∀ m, productCoeff b (a m)) → coeffBound2 b (· ∈ natSmulCancels D.X θ) → Q.IntSquareMatrix b D.X θ S → CutOutOverIntegers2 D.L D.y₀ θ' (A 60 b) S
def HolomorphicCoordinateHeightComparison : Prop := ∀ (D : Datum2) M Γ, 0 < M → IsArithmeticSubgroup D.L D.y₀ Γ → ∀ S V W, Optimal2 D.L D.y₀ Γ V W →
  IsLeast {S | IsSpecialSet D.L D.y₀ Γ S ∧ W ⊆ S} S → Comp2 D.L D.y₀ Γ W (V ∩ orbitSet (D.level2 M) S)
def transferAcrossDomain : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ J' ∈ hermitianDomain2 L J, ∀ M R r (θ : Fin r → Frame2 L J → ℂ) ζ, ImportedModel L J θ M R ζ →
  ∃ θ' : Fin r → Frame2 L J' → ℂ, ImportedModel L J' θ' M R ζ ∧ ∀ C k c, uniformCountingBound L J' θ' M R ζ C k ∧ orbitClosureBounds L J' θ' M c →
    uniformCountingBound L J θ M R ζ C k ∧ orbitClosureBounds L J θ M c
def uniformFromCore : Prop := F.SpecialStructureSpec → optimalBoundsFromThetaInputs → InvariantsSeparateCartanOrbits → BoundedHomogeneousRepresentatives → transferAcrossDomain → scaledIntegralityTransitivity → FrobeniusGradingExists → projectiveModelCountingStatement → HolomorphicCoordinateHeightComparison → ∀ F, ReductionInputs F → AdaptedPolynomialBasis F → Q.BoundedDefiningMatrices F → OrderedLevels

end PureShimuraBounds2.FinitenessProof
