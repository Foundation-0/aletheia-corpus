/- Reading edition
Proves that an isolated point of a definable set of bounded complexity has bounded
coordinates, together with iterated bound composition and a related analytic statement.
-/

import P.SpecialPoints.N.NormalizedThetaReductionStatements
import P.SpecialPoints.A.AnalyticAndHomogeneousToolkit
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds

set_option autoImplicit false
namespace PureShimuraBounds2.ThetaCoordinateBounds.Morphism3
open PureShimuraBounds2.K Filter Topology

theorem iterate_comp_eq_add (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem analytic_dilation_rigidity : AnalyticDilationRigidity := fun _ _ _ _ _ _ p0 p1 v hE e =>
  ⟨fun h => (eventually_eq_homogeneous_taylor_term p0 p1 v hE e 0 (by rw [h, map_one, pow_zero])).mono fun _ u => by simpa using u,
    fun h => (eventually_eq_homogeneous_taylor_term p0 p1 v hE e 1 (by rw [h, pow_one])).mono fun _ u => by simpa using u⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem bounded_coords_of_isolated_point {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {x} (b : ScaleAtLeast65536 R) (l : Fintype.card σ ≤ R) (h : coeffBound2 R S) (s : S x)
    (i : ∀ᶠ y in 𝓝[≠] x, ¬ S y) : hasBoundedCoords ℂ (A 5 R) x := fun j => by
  have : levelPowerOperator (hFrame7 b) (Fintype.card σ) 0 := ⟨l⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) h).realPeriodCoords.comp
  have d : PointedDifferentialAlgebra (A 1 R) fun p : Unit × (σ → ℂ) => S p.2 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y, S y → (∀ i, ‖y i - p.2 i‖ ≤ ε) → y = p.2 := predicate_bound_ack_six b
  have c : lexKey ℝ (σ → ℂ) ≤ A 1 R := le_ack_six_of_scale_bound b _
  have r : firstRadius ℝ (A 2 (A 1 R)) () x := ((everyAtom.real_fiber_witnesses Unit _ _ ((hcLe3 b).exists_model_with_given_periods 1) (Nat.zero_le _) c _ d () () x ⟨s, eventually_not_iff_isolated_in_closed_box.1 i⟩).2 (by simpa only [eventually_not_iff_isolated_in_closed_box] using countable_isolated_points S)).1
  rw [iterate_comp_eq_add] at r
  have t : hasBoundedCoords ℝ (A 1 (A 3 R)) x := everyAtom.coordinate_height_transfer.2.1 Unit _ _ ((hcLe3 b).exists_model_with_given_periods 3) (Nat.zero_le _) (c.trans ((hcLe3 b).up (i := 1) (j := 3))) _ _ (·.elim) r
  rw [iterate_comp_eq_add] at t
  exact iterate_comp_eq_add 1 4 R ▸ (everyAtom.coordinate_height_transfer.2.2 _ (x j.1) ((hcLe3 b).exists_model_with_given_periods 4)).2 fun k => t (j.1, k)
theorem first_joint_of_inputs : LinearDescentOfTrivialTorsionFiber := fun _ _ _ _ _ b l h s i j => AlgebraicHeight.alg_bound_mono (bounded_coords_of_isolated_point b l h s i j) ((hcLe3 b).up (i := 5) (j := 15))

end PureShimuraBounds2.ThetaCoordinateBounds.Morphism3
