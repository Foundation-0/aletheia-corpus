/- Reading edition
Constructs, for each bounded size, a datum with a rational representation whose height and
generator images are bounded by an explicit Ackermann-type level.
-/

import P.PureShimura.B.BoundedIntegralSymplecticBasis
import P.SpecialPoints.E.EffectiveDomainPointBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.DomainPointBounds
open Matrix PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimuraBounds2 PureShimuraBounds2.K
open PureShimuraBounds2.ValuationMatrixBounds (bounded_datum_mono2 bounded_coords_mono2)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : Datum2}
theorem exists_bounded_representation4 (l1 : Siegel2.coefficientNorm2) (locUnif : Siegel2.LocalUniformization) (pt : HermitianTransfer.DomainPointsHaveHermitianLifts) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) {k : ℕ} (l : k ≤ R) (s : ScaleAtLeast65536 R) :
    ∃ (G : Datum2) (ρ : Vec2 G.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily k ℚ) (π : _), IsSiegelModel G ρ π ∧ isBoundedDatum G (A 74 R) ∧ ∀ i, ReducedFourVertexData (A 74 R) (ρ (Pi.single i 1)) := by
  obtain ⟨n, n1, L, b, h, hcInput, c1⟩ := ResidueSubspaceFamily.exists_bounded_symplectic_basis2 k
  obtain ⟨y, m, π, t⟩ := ResidueSubspaceFamily.exists_siegelModel_of_basis l1 locUnif pt on h
  have : levelPowerOperator (hcLe3 s) k 0 := ⟨l⟩
  obtain ⟨T, t0, t1, t2, hDoubleLe, hALe⟩ : ∃ T, ScaleAtLeast65536 T ∧ (k + k) * (k + k) ≤ T ∧ 2 * (k + k) ^ 4 ≤ T ∧ k + k ≤ T ∧ A 65 T ≤ A 74 R :=
    ⟨(hcLe3 s).affineLineGrading 9, (hcLe3 s).exists_model_with_given_periods 9, le_affineLineGrading_of_le (hcLe3 s) _ 9, le_affineLineGrading_of_le (hcLe3 s) _ 9, le_affineLineGrading_of_le (hcLe3 s) _ 9, (Function.iterate_add_apply (ack 6) 65 9 R).ge⟩
  have c : ∀ {x : ℤ} {Z : ℕ}, x.natAbs ≤ Z → |x| ≤ Z := fun h => (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 h)
  obtain ⟨z, o, a⟩ := ValuationMatrixBounds.DomainPointBounds.exists_point_with_bounded_coords ⟨n, L, y, m⟩ t0 ⟨n1.trans t1, fun i j l => c ((c1 i j l).trans t2)⟩
  replace a := bounded_coords_mono2 a hALe
  replace hALe := (P.le_ack_iterate2 65 T).trans hALe
  generalize A 74 R = Z at *
  exact ⟨⟨n, L, z, mem_periods_of_mem_domain o⟩, ResidueSubspaceFamily.taggedConsistencyRows ℚ b, π, ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, (congrArg (Set.BijOn π _) (component_eq_domain o)).mpr t.2.2.2.2.1, t.2.2.2.2.2⟩,
    ⟨t0.trans hALe, ⟨n1.trans (t1.trans hALe), fun i j l => c ((c1 i j l).trans (t2.trans hALe))⟩, a⟩, fun i p q =>
      (congrArg (flagWeightsSatisfy Z) (congrFun₂ (ResidueSubspaceFamily.basisCombination_single i) p q)).mpr (AlgebraicHeight.of_int_cast_abs_le (c ((hcInput i p q).trans (hDoubleLe.trans hALe))) (P.eq_zero_of_zsmul_eq_zero (t0.trans hALe)))⟩
end ShimuraComponentBounds.DomainPointBounds
