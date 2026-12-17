/- Reading edition
Defines the special closure of a point via congruence-subgroup orbits, its complexity,
Gaussian filtration data and counting hypotheses, and states the Prop-level specifications
linking them to finiteness of optimal subvarieties.
-/

import P.SpecialPoints.E.EffectiveZilberPinkFormulations
import P.PureShimura.A.ArithmeticQuotientAxiomChain
import P.AdditionalResults.H.HomogeneousEquationsAndPointCounting

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.F
open PureShimura2 PureShimura2.Datum2 Matrix
open Siegel2 (HasTranscendenceDegreeAtMost partitionEntropy)
open Siegel2.F (coordForm)
open GrowthBounds (IsCutOutByHomogeneousEquations HasExceptionalPointCountBound)

section
variable (D : Datum2) (M : ℕ) {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ)
def specialClosure (y : Vec2 D.n ℝ) : Set (Vec2 D.n ℝ) := orbitSet (D.level2 M) (D.subspaceSlice (D.partner y) y)
def hasComplexity (S : Set (Vec2 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.IsAdmissibleExtension U y ∧ D.PrimePowerOrbitLocalSpec U N ∧ S = orbitSet (D.level2 M) (D.subspaceSlice U y)
abbrev isSpecialSet := IsSpecialSet D.L D.y₀ (D.level2 M)
def fundamentalDomainReach (PP : Finset (IntGL D.n)) (c : ℝ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.level2 M, ∃ P ∈ PP, D.IntegralChangeOfBasis P c (act2 γ y)
def projectionEntryBound (P : IntGL D.n) (c C : ℝ) : Prop := ∀ U y N, D.IntegralChangeOfBasis P c y → D.TorsionMatrixCompatibility U y → D.PrimePowerOrbitLocalSpec U N →
  ∃ v : SquareMatrix D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, matrixCentralizer (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • matrixCentralizer a - matrixCentralizer (v *ᵥ a)) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0
def polyTorsionLevelBound (b : ℕ) : Prop := ∀ d, ∀ p ∈ D.X, Siegel2.F.BoundedAlgebraicDegree ⊥ d (θ p) → ∃ N ≤ b * d ^ b, hasComplexity D M (specialClosure D M p) N
def countingYieldsCurve (𝔉 : Vec2 D.n ℝ → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e → IsCutOutByHomogeneousEquations D.X θ Set.univ δ V →
  ∀ (T : ℝ) (S : Finset (Vec2 D.n ℝ)) (v : Vec2 D.n ℝ → SquareMatrix D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.PreservesPeriodFlag ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → Vec2 D.n ℝ) (w : ℂ → SquareMatrix D.n ℂ),
      D.LocalModelGrowth y ∧ Siegel2.IsHolomorphicAtIdentity (partitionEntropy w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ HasTranscendenceDegreeAtMost 1 (partitionEntropy w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.PreservesPeriodFlag (w t) (y t)
def GaussianFiltrationData (b : ℕ) (C : ℕ → ℕ → ℕ) : Prop := 0 < b ∧ ∃ PP c, PP.card ≤ b ∧ fundamentalDomainReach D M PP c ∧
  ∀ P ∈ PP, projectionEntryBound D P c b ∧ countingYieldsCurve D θ (D.IntegralChangeOfBasis P c) C
def optimalFinitenessBound (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop := ∀ Γ, D.level2 M ≤ Γ → Γ ≤ D.level2 1 → ∀ V, Closed2 D.L D.y₀ Γ V →
  (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree2 d K ∧ ζ ∈ K ∧ IsCutOutByHomogeneousEquations D.X θ K δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree2 d K → ζ ∈ K → IsCutOutByHomogeneousEquations D.X θ K δ V →
    {W | Optimal2 D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | Optimal2 D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, Optimal2 D.L D.y₀ Γ V W → (∃ Z, IsCutOutByHomogeneousEquations D.X θ K ω Z ∧ Comp2 D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | IsSpecialSet D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost2 D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def AuxiliaryBounds {r : ℕ} (θ' : Fin r → Frame2 D.L D.y₀ → ℂ) (ζ : ℂ) (a : ℕ) : Prop := ∀ K : IntermediateField ℚ ℂ, ζ ∈ K → ∀ (δ : ℕ) V,
  (CutOutOverField2 D.L D.y₀ θ' K δ V → IsCutOutByHomogeneousEquations D.X θ K (a * δ) V) ∧ (IsCutOutByHomogeneousEquations D.X θ K δ V → CutOutOverField2 D.L D.y₀ θ' K (a * δ : ℕ) V)
end

def SpecialClosureSpec : Prop := ForAllThetaBases fun D M _ _ θ => (∀ S, isSpecialSet D M S ↔ ∃ U y, D.IsAdmissibleExtension U y ∧ S = orbitSet (D.level2 M) (D.subspaceSlice U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | isSpecialSet D M S ∧ p ∈ S} (specialClosure D M p) ∧ Siegel2.F.dim D.X (coordForm θ) (specialClosure D M p) = D.sd p ∧
    ∀ N, hasComplexity D M (specialClosure D M p) N ↔ ∃ U, D.IsAdmissibleExtension U p ∧ D.hFinMod U p = D.sd p ∧ D.PrimePowerOrbitLocalSpec U N
def CurveInducesAtypicalStatement : Prop := ForAllThetaBases fun D M _ _ θ => ∀ V U N v (y : ℂ → Vec2 D.n ℝ) (w : ℂ → SquareMatrix D.n ℂ),
  Siegel2.F.Closed2 D.X (coordForm θ) V → D.LocalModelGrowth y → Siegel2.IsHolomorphicAtIdentity (partitionEntropy w) → HasTranscendenceDegreeAtMost 1 (partitionEntropy w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.IsCellProjection U N v → D.IsAdmissibleExtension U (y 0) → D.hFinMod U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.PreservesPeriodFlag (w t) (y t)) → Siegel2.F.IsOptimalAt D.X θ (specialClosure D M) V (y 0)
def FundamentalDomainCoverExists : Prop := ∀ (D : Datum2) M, 0 < M → ∃ c PP, 0 < c ∧ fundamentalDomainReach D M PP c
def SpecialStructureSpec : Prop := ∀ (S : Scheme2) (D : Datum2) M, 0 < M → 3 ∣ M → ∀ ζ, (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ} →
  Siegel2.F.Spec D.X ((S.C D).θ M) (isSpecialSet D M) (specialClosure D M) (hasComplexity D M) ζ
def sourceTorsionLevel : Prop := ∀ S, torsionLevelFromThreeBounds S → ∀ (D : Datum2) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, polyTorsionLevelBound D M ((S.C D).θ M) b
def CountingYieldsCurveStatement : Prop := ForAllThetaBases fun D _ _ _ θ => ∀ P c, 0 < c → ∃ C, countingYieldsCurve D θ (D.IntegralChangeOfBasis P c) C
def GaussianFiltrationComplexityBound : Prop := ForAllThetaBases fun D M _ _ θ => ∀ b C δ n, GaussianFiltrationData D M θ b C → 0 < n →
  HasExceptionalPointCountBound D.X θ (specialClosure D M) (hasComplexity D M) δ n (b * C δ (2 * n) * b)
def OptimalFinitenessFromThetaBounds : Prop := ForAllThetaBases fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → Siegel2.F.Spec D.X θ (isSpecialSet D M) (specialClosure D M) (hasComplexity D M) ζ →
  GaussianFiltrationData D M θ b C → polyTorsionLevelBound D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    optimalFinitenessBound D M θ ζ (fun δ e => (slotDegree 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def PeriodCoordinatesSatisfyDomain : Prop := ForAllThetaBases fun D M _ _ θ => Siegel2.F.idealDefinedOver θ Siegel2.F.AlgNumbers D.X → ∀ ζ, IsAlgebraic ℚ ζ →
  ∃ (R r a : ℕ) (θ' : Fin r → Frame2 D.L D.y₀ → ℂ) (ζ' : ℂ), ζ ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ImportedModel D.L D.y₀ θ' M R ζ' ∧ AuxiliaryBounds D θ θ' ζ' a

end PureShimuraBounds2.F
