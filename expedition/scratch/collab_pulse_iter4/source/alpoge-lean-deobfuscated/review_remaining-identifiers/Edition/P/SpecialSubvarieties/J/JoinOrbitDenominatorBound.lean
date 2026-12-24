/- Reading edition
Combines denominator bounds for two admissible subspaces at a point into an iterated bound
for their join, using polynomial orbit control.
-/

import P.PureShimura.C.CellProjectionsAndSlTwoFrames
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections
import P.SpecialPoints.G.GrowthFactorMonotonicity

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.DomainPointBounds
open Matrix PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimuraBounds2 PureShimuraBounds2.K
open PureShimuraBounds2.ValuationMatrixBounds (bounded_datum_mono2 bounded_coords_mono2)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : Datum2}
variable (g : MonotoneWithAckermannLowerBound F)
include g
theorem sup_orbit_bound {c : ℕ} (c1 : c ≤ A 30 R) (h : ∀ U X, SpannedByBounded U X → ∀ y, D.TorsionMatrixCompatibility U y → ∃ N ≤ (X + 2) ^ c, D.PrimePowerOrbitLocalSpec U N) (red : PureShimuraBounds2.AdaptedPolynomialBasis F) (s : isBoundedDatum D R)
    {U V : RationalSubspace D.n} {y m n} (u : D.TorsionMatrixCompatibility U y) (v : D.TorsionMatrixCompatibility V y) (w : D.TorsionMatrixCompatibility (U ⊔ V) y)
    (m1 : m ≤ R) (d : D.PrimePowerOrbitLocalSpec U m) (n1 : n ≤ R) (e : D.PrimePowerOrbitLocalSpec V n) : ∃ N ≤ hxPolar F R, D.PrimePowerOrbitLocalSpec (U ⊔ V) N := by
  obtain ⟨γ, hγ, r⟩ := (red D R s).1 y u.1
  have a := fun γ h => (((canonical_heights_holds3 D 3).1 γ).1 h).1
  have tr := fun U (o : D.TorsionMatrixCompatibility U y) => (PrimeFiltrationFamily.translateWitt canonical_heights_holds3 lie_domain_transport_by_isomorphism2 (a γ hγ) o).1
  have k : ∀ U N, D.TorsionMatrixCompatibility U y → N ≤ R → D.PrimePowerOrbitLocalSpec U N → SpannedByBounded (U.map (castMap2 γ).mulVecLin) ((scaleOfGrowthBound g s.1).affineLineGrading 2 * R ^ 2) := fun U N o l d => by
    obtain ⟨p, q⟩ := PureShimura2.LinearGroup.exists_cell_projection (PrimeFiltrationFamily.projection_level_map_aut (a γ hγ) d)
    refine EffectiveHeightBounds4.le_of_basis_mem q (tr U o) fun i => Submodule.subset_span ⟨(q.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (p *ᵥ Pi.single i 1) j = p j i by simp]
    exact ((red D _ (bounded_datum_mono2 s (J.le_ground_apply g R))).2.1 _ _ N p r (tr U o) q j i).trans
      (by exact_mod_cast Nat.mul_le_mul_left (F (F R)) (Nat.pow_le_pow_left l 2))
  obtain ⟨N, l, hNl⟩ := h _ _ (HeightBoundedSubspaces.sup2 (k U m u m1 d) (k V n v n1 e)) _ (Submodule.map_sup U V (castMap2 γ).mulVecLin ▸ tr _ w)
  have : levelPowerOperator (scaleOfGrowthBound g s.1) c 4 := ⟨c1.trans (aLeM g (n := 4) (by omega) R)⟩
  refine ⟨N, l.trans (le_affineLineGrading_of_le (scaleOfGrowthBound g s.1) _ 99), ?_⟩
  have := PrimeFiltrationFamily.projection_level_map_aut (a _ (inv_mem hγ)) hNl
  rwa [← Submodule.map_sup, ← Submodule.map_comp, ← mulVecLin_mul, show castMap2 γ⁻¹ * castMap2 γ = 1 from (cast_integral_matrix_inv_products γ).2, mulVecLin_one,
    Submodule.map_id] at this
end ShimuraComponentBounds.DomainPointBounds
