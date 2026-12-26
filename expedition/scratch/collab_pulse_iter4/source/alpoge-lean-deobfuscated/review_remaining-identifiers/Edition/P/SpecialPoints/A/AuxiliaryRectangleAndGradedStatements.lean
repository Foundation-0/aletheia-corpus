/- Reading edition
Defines propositions asserting that bounded data yield rectangle representations with
kernel contexts, block statements, and graded families with bounded rank presentations
compatible with prime-indexed valuation conditions.
-/

import P.SpecialPoints.F.FrobeniusLiftAndConductorSpecs
import P.SpecialPoints.E.EffectiveChartAndFrameStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.Lattice3
open normProduct (Place2 GradedPairingData GlobalChartModel FiniteIntegralCover)
open normalizationMatrix (IsScaledLinearChange IsWeightLabelMatch GoodReductionPrimeData)
variable (F : ℕ → ℕ) (S : Scheme2)
def BoundedCompatibleGradedLieData : Prop := ∀ (D : Datum2) R, isBoundedDatum D R → ∃ (s : GradedPairingData) (l : ℕ) (H : PureShimura2.Transfer4.WeightedLieData s.N l), ∃ ν 𝒬 E₀, PureShimuraBounds2.C.BoundedGradedLieData (F R) s H ν 𝒬 ∧ matrixSubring2.CompatibleData D s E₀
def BoundedDomainModelCondition : Prop := ForAllBoundedDomainModels S fun _ _ _ _ o m R => PureShimuraBounds2.C.Condition (F R) o m
def firstStageValue : Prop := truncatedSpace S fun D 𝔱 _ o m x R => ∀ ε, IsScaledLinearChange (S.C D) o m ε → ∃ (s : GradedPairingData) (l : ℕ) (H : PureShimura2.Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : TriBits) (W : extendLie.CompatibleTransport D (S.C D) s K), IsWeightLabelMatch s H μ ∧ (Small2 s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ boundedAlgField (F R) ∧ PureShimuraBounds2.C.boundedArithmeticModel (F R) W) ∧ R.factorial ∣ N₀ ∧
    boundedAlgField R ≤ K ∧ W.FieldOfDefinition H N₀ ∧ W.isogenyIntegralAway N₀ ∧ W.shareChannel o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : Place2 p) r m₀ δ,
      GoodReductionPrimeData (S.C D) 𝔱 o m x v K r m₀ δ → W.GoodPrimeData N₀ v
def BoundedGlobalChartCoverWithReduction : Prop := truncatedSpace S fun D 𝔱 _ o m x R => ∀ ε, IsScaledLinearChange (S.C D) o m ε → ∃ (s : GradedPairingData) (l : ℕ) (H : PureShimura2.Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : TriBits) (𝒢 : Set (GlobalChartModel (S.C D) s K N₀)), IsWeightLabelMatch s H μ ∧ (Small2 s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ boundedAlgField (F R) ∧ ∀ g ∈ 𝒢, PureShimuraBounds2.C.RankPresentation (F R) g) ∧
    0 < N₀ ∧ R.factorial ∣ N₀ ∧ boundedAlgField R ≤ K ∧ FiniteIntegralCover (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : Place2 p) r m₀ δ,
      GoodReductionPrimeData (S.C D) 𝔱 o m x v K r m₀ δ → ∃ 𝒜, normProduct.StructuralData v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm

end PureShimuraBounds2.M
