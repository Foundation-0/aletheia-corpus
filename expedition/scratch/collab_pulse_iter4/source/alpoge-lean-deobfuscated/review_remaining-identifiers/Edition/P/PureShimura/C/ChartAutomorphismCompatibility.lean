/- Reading edition
States that rational automorphisms landing in the level-three subgroup act on admissible
chart data by left multiplication with complex group elements.
-/

import P.PureShimura.C.CoherentCongruenceAndChartCloseness
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Datum2 K
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex SubFamily inSomeLocalChart GaussianRayAgreement)
variable {D : Datum2} {C : D.ThetaFamilyData} {p M M' d d' : ℕ} {y y' y'' z z' : Vec2 D.n ℝ} {α β : SquareMatrix D.n ℚ} {γ γ' : IntGL D.n}
  {a a' a'' b k k' η : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
def RationalAutomorphismActsOnCharts : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ d α, IsBoundedIsogeny D D d α → auxWidth p α ∈ levelCongruenceSet D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.On2 x y E →
  ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), E * ratMatrixToComplex α = g * E
section
variable {v : normProduct.Place2 p}
variable [Fact p.Prime] {s : normProduct.GradedPairingData} {c : GaussianRayAgreement v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
end
variable [Fact p.Prime] (e : Environment D C p)
variable {e}
variable (h3 : 3 < p)
include h3
end PureShimura2.LatticeModel.A
