/- Reading edition
Formulates statements that bounded reduction inputs give auxiliary polynomials, and that
period-based component bounds transfer between level subgroups, assembling them toward the
final Ackermann-type counting theorem.
-/

import P.SpecialPoints.A.AuxiliaryPolynomialReductionStatements
import P.SpecialPoints.A.AutomorphicReductionInputs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.U
open PureShimura2 PureShimura2.Datum2 MvPolynomial
open GrowthBounds (IsCutOutByHomogeneousEquations)

def BoundedAuxiliaryPolynomial : Prop := ∀ F, ReductionInputs F → ∀ (D : Datum2) (C : D.ThetaFamilyData) R, isBoundedDatum D R → SourceSlot C → auxiliaryPolynomialExists2 D (C.θ 3) fun d => hxPolar F (d + R)
def BoundedAuxiliaryReduction : Prop := auxiliaryStatement2 → ProductModelCompatibility → ProductEquationBound → KeyVanishingStatement → PureShimuraBounds2.F.SpecialStructureSpec → PureShimuraBounds2.F.OptimalFinitenessFromThetaBounds → BoundedAuxiliaryPolynomial
def ComponentBoundsFromPeriods : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) b (c : ℕ → ℕ) (r : ℕ) (θ' : Fin r → Frame2 D.L D.y₀ → ℂ) ζ a, ScaleAtLeast65536 b → IsPlaneNorm C 3 b → a ≤ b → Monotone c →
  ImportedModel D.L D.y₀ θ' 3 b ζ → PureShimuraBounds2.F.AuxiliaryBounds D (C.θ 3) θ' ζ a → (∀ δ V, IsCutOutByHomogeneousEquations D.X (C.θ 3) Set.univ δ V → optimalFamilyBounds D (C.θ 3) Set.univ (c δ) V) →
  HasComponentBounds D.L D.y₀ (level2 D.L D.y₀ 3) fun δ => A 1 (c δ + b)
def adicIdeal : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ Λ Γ i (c : ℕ → ℕ), ScaleAtLeast65536 i → Index2 L J Λ i → Index2 L J Γ i → Monotone c →
  HasComponentBounds L J Λ c → HasComponentBounds L J Γ fun δ => A 1 (c (A 1 (δ + i)) + i)
def AutomorphicZilberPinkReduction : Prop := BoundedAuxiliaryPolynomial → IterationCountBound → ComponentBoundsFromPeriods → adicIdeal → transferAcrossDomain → ∀ F, ReductionInputs F → PeriodCoordinatesSatisfyDomain F → AckermannComponentBoundsForm

end PureShimuraBounds2.U
