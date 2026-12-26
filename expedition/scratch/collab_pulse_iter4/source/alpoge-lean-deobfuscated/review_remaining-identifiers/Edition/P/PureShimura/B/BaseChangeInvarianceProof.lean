/- Reading edition
Proves base-change invariance of the bounded-degree predicates at every environment by
combining preservation under ring maps with reflection along injective maps and p-adic
divisibility arguments.
-/

import P.PureShimura.A.AdjustedDegreeBaseChangeInvariance
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.CrystallinePairRelationAxioms
import P.PureShimura.L.LevelledUniformPrimeBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits MvPolynomial
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L L' N d : ℕ} {a a' : GaussianRayAgreement e.w 𝒞 e.s L}
  {b b' : GaussianRayAgreement e.w 𝒞 e.s L'} {κ κ' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : SquareMatrix e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : SquareMatrix D.n ℚ}
variable (h3 : 3 < p) (m : κ ∈ levelCongruenceSet D p 3) (m' : κ' ∈ levelCongruenceSet D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (three_dvd_three_mul : 3 ∣ L') (h : IsBoundedIsogeny D D d α)
  (h' : IsBoundedIsogeny D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * auxWidth p α = auxWidth p α' * κ)
include h3 m m' c l three_dvd_three_mul h h' o o' t
omit h3 m m' c l three_dvd_three_mul h h' o o' t
theorem base_change_invariance2 : BaseChangeInvariance := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( levelled_prime_gt_three.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨map12 β, of_injective3 β, fun s r h i f t =>
  pow_dvd_of_saturated s r i _ (map_val8 β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => map13 β h, fun P => ⟨bounded_degree_of_adjusted P h, lower_triangular_of_bounded_degree (bounded_degree_of_adjusted P h)⟩,
    fun _ c => adjusted_degree_congr c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l three_dvd_three_mul m k k' o o' t => adjusted_degree_transport h3 m m' c l three_dvd_three_mul k k' o o' t h⟩⟩)
end PureShimura2.LatticeModel.X
