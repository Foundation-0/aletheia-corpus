/- Reading edition
Proves a uniform large-prime statement about charts and ratios of coordinate values lying
in a valuation ring by unfolding it directly with the constant one.
-/

import P.PureShimura.W.WittPairCompatibleLiftEvaluation
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
open Matrix LatticeModel LatticeModel.K LatticeModel.A Datum2 MvPolynomial
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex PreservesIntegralityOnKernel BoxTagIndex SchemeClass)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L M N d k : ℕ} {a a' : LevelStructure2 e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (SquareMatrix D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : SquareMatrix e.s.N B}
  {α : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {E E' : EnvironmentMatrix e} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : SquareMatrix e.s.N P} (T : BoxTagIndex a a' 𝓗 B ι ι' ω ζ k c)
include T
end
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : SquareMatrix e.s.N P)
end
variable {a a' : LevelStructure2 e (3 * M)} (hCoprime24 : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include hCoprime24 m m'
omit hCoprime24 m m' in
theorem chart_cover_uniform_of_large_primes : WitnessAndValuationCriteria := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ hCoprime24 _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := extended_group_law_consequences hCoprime24 m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := extended_group_law_consequences hCoprime24 m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    curve_valuation_ratio_cases hCoprime24 m m'⟩⟩
end PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
