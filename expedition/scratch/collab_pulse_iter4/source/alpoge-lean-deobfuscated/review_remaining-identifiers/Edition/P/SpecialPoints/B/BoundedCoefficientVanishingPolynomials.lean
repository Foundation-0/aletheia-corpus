/- Reading edition
Shows that homogeneous polynomial relations among points of bounded algebraic height can
be replaced by nonzero relations of the same degree whose coefficients also have bounded
height.
-/

import P.SpecialPoints.S.SmallPointActionBoundedness
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
open PureShimura2 PureShimuraBounds2.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ScaleAtLeast65536 Z) {P : MvPolynomial σ ℂ}
theorem normalize_isHomogeneous_of_offdeg_zero [DecidableEq σ] {c : polynomialGrowthLiftSubring σ j → ℂ} (h : ∀ μ : {μ : polynomialGrowthLiftSubring σ j // Finsupp.weight 1 (normExponent μ) ≠ j}, c μ.1 = 0) :
    (normalize_permutation_endpoints c).IsHomogeneous j := fun μ n => by
  obtain ⟨μ, rfl⟩ : μ ∈ Set.range normExponent := by_contra fun q => n (coeff_zero_outside_exponent_range _ q)
  exact by_contra fun q => n ((coeff_polynomial_of_coeffs _ _).trans (h ⟨μ, q⟩))
include z
theorem exists_bounded_coords_of_invariant [FiniteCoords ℂ β] {S : Unit × β → Prop} (hInvariant26 : coeffBound2 (A 1 Z) S) (cc : lexKey ℂ β ≤ A 1 Z) {b} (h : S ((), b)) :
    ∃ b, S ((), b) ∧ hasBoundedCoords ℂ (A 4 Z) b := by
  obtain ⟨c, c1, hSpec⟩ := (everyAtom.complex_fiber_witnesses Unit _ (A 1 Z) ((hcLe3 z).exists_model_with_given_periods 1) (Nat.zero_le _) cc _ hInvariant26 () () b h).1
  rw [ack_iterate_comp] at hSpec
  have al : hasBoundedCoords ℂ (A 1 (A 3 Z)) c := everyAtom.coordinate_height_transfer.1 Unit _ _ ((hcLe3 z).exists_model_with_given_periods 3) (Nat.zero_le _) (cc.trans (ack_iterate_mono_index2 (by omega) Z)) _ _ (·.elim) hSpec
  rw [ack_iterate_comp] at al
  exact ⟨c, c1, al⟩
theorem identity_intertwines (l : Fintype.card σ ≤ Z) (l' : j ≤ Z) {x : ι → σ → ℂ} (s : ∀ y i, flagWeightsSatisfy Z (x y i)) (p : P.IsHomogeneous j) (n : P ≠ 0)
    (e : ∀ y, eval (x y) P = 0) : ∃ Q : MvPolynomial σ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous j ∧ productCoeff (A 4 Z) Q ∧ ∀ y, eval (x y) Q = 0 := by
  classical
  have : levelPowerOperator (hFrame7 z) (Fintype.card σ) 0 := ⟨l⟩
  have : levelPowerOperator (hFrame7 z) j 0 := ⟨l'⟩
  have : ∀ y, smallCols ℂ (hFrame7 z) (x y) 0 := fun y => ⟨fun i => s y i.1⟩
  have hDegLe := polynomial_of_coeffs_eq_self2 p.totalDegree_le
  obtain ⟨μ₀, n₀⟩ : ∃ μ : polynomialGrowthLiftSubring σ j, P.coeff (normExponent μ) ≠ 0 := by_contra fun q => n (hDegLe.symm.trans
    (Finset.sum_eq_zero fun μ _ => (congrArg (monomial (normExponent μ)) (not_not.1 fun t => q ⟨μ, t⟩)).trans (map_zero _)))
  have hInvariant26 : coeffBound2 (A 1 Z) fun c : Unit × (polynomialGrowthLiftSubring σ j → ℂ) => (∀ μ : {μ : polynomialGrowthLiftSubring σ j // Finsupp.weight 1 (normExponent μ) ≠ j}, c.2 μ.1 = 0) ∧
      (∀ y, eval (x y) (normalize_permutation_endpoints c.2) = 0) ∧ c.2 μ₀ ≠ 0 := predicate_bound_ack_six z
  obtain ⟨c, ⟨c1, c2, hCoeffBound⟩, al⟩ := exists_bounded_coords_of_invariant z hInvariant26 (le_ack_six_of_scale_bound z _) (b := fun μ => P.coeff (normExponent μ))
    ⟨fun μ => by_contra fun n => μ.2 (p n), fun y => (congrArg _ hDegLe).trans (e y), n₀⟩
  exact ⟨normalize_permutation_endpoints c, fun t => hCoeffBound ((coeff_polynomial_of_coeffs c μ₀).symm.trans (by rw [t]; rfl)), normalize_isHomogeneous_of_offdeg_zero c1,
    polynomial_bound_of_coeff_bounds (fun μ => al (μ, ())) ((le_ack_six_of_scale_bound z _).trans (ack_iterate_mono_index2 (by omega) Z)), c2⟩
theorem exists_bounded_homogeneous_solution (l : Fintype.card σ ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) {x x' : ι → σ → ℂ} {a b : ι → Option κ → ℂ}
    (s : ∀ y, (∀ i, flagWeightsSatisfy Z (x y i) ∧ flagWeightsSatisfy Z (x' y i)) ∧ ∀ i, flagWeightsSatisfy Z (a y i) ∧ flagWeightsSatisfy Z (b y i)) (y₀ : ι) (o : κ)
    {S : (κ → MvPolynomial σ ℂ) → ℂ → Prop} (e : ∀ Q ρ, S Q ρ ↔ (∀ y i, eval (x y) (Q i) * b y (some i) = a y (some i) * eval (x y) (Q o)) ∧
      (∀ y, eval (x' y) (Q o) * b y none = ρ * (a y none * eval (x y) (Q o))) ∧ eval (x y₀) (Q o) ≠ 0)
    {Q ρ} (p : ∀ i, (Q i).IsHomogeneous j) (h : S Q ρ) : ∃ Q ρ, (∀ i, (Q i).IsHomogeneous j ∧ productCoeff (A 4 Z) (Q i)) ∧ S Q ρ := by
  classical
  have : levelPowerOperator (hFrame7 z) (Fintype.card σ) 0 := ⟨l.1⟩
  have : levelPowerOperator (hFrame7 z) j 0 := ⟨l.2.1⟩
  have : levelPowerOperator (hFrame7 z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, smallCols ℂ (hFrame7 z) (x y) 0 := fun y => ⟨fun i => ((s y).1 i.1).1⟩
  have : ∀ y, smallCols ℂ (hFrame7 z) (x' y) 0 := fun y => ⟨fun i => ((s y).1 i.1).2⟩
  have : ∀ y i, smallCols ℂ (hFrame7 z) (a y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).1⟩
  have : ∀ y i, smallCols ℂ (hFrame7 z) (b y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).2⟩
  have hInvariant26 : coeffBound2 (A 1 Z) fun c : Unit × (κ → polynomialGrowthLiftSubring σ j → ℂ) × ℂ =>
      (∀ i (μ : {μ : polynomialGrowthLiftSubring σ j // Finsupp.weight 1 (normExponent μ) ≠ j}), c.2.1 i μ.1 = 0) ∧
      (∀ y i, eval (x y) (normalize_permutation_endpoints (c.2.1 i)) * b y (some i) = a y (some i) * eval (x y) (normalize_permutation_endpoints (c.2.1 o))) ∧
      (∀ y, eval (x' y) (normalize_permutation_endpoints (c.2.1 o)) * b y none = c.2.2 * (a y none * eval (x y) (normalize_permutation_endpoints (c.2.1 o)))) ∧
        eval (x y₀) (normalize_permutation_endpoints (c.2.1 o)) ≠ 0 := predicate_bound_ack_six z
  obtain ⟨c, ⟨c1, c2⟩, al⟩ := exists_bounded_coords_of_invariant z hInvariant26 (le_ack_six_of_scale_bound z _) (b := (fun i μ => (Q i).coeff (normExponent μ), ρ)) ⟨fun i μ => by_contra fun n => μ.2 (p i n), by
    simp only [fun i => polynomial_of_coeffs_eq_self2 (p i).totalDegree_le]
    exact (e Q ρ).1 h⟩
  exact ⟨fun i => normalize_permutation_endpoints (c.1 i), c.2, fun i => ⟨normalize_isHomogeneous_of_offdeg_zero (c1 i), polynomial_bound_of_coeff_bounds (fun μ => al (.inl (i, μ, ()))) ((le_ack_six_of_scale_bound z _).trans (ack_iterate_mono_index2 (by omega) Z))⟩,
    (e _ _).2 c2⟩
end PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
