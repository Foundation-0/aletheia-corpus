/- Reading edition
Shows that sufficiently large multiples of the base point withstand bounded perturbations
in Killing pairing inequalities and derives a bounded integral vector.
-/

import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.PureShimura.P.PositiveDefiniteNormComparisons

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.Ackermann2.PolynomialGrowthEstimates
open PureShimura2 Matrix Filter PureShimuraBounds2.K PureShimura2.LinearGroup.DomainOrbitGeometry
def FormAlgebra (D : Datum2) (u : ℝ) : Prop := (∀ i, |D.y₀ i| ≤ u) ∧ ∀ x ∈ D.X, ∀ e : Vec2 D.n ℝ, (∀ i, |e i| ≤ 1) →
  0 ≤ -((u • D.y₀ + e) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x) ∧ ∀ i, |x i| ≤ -((u • D.y₀ + e) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x)
theorem eventually_low_gap_top (D : Datum2) : ∀ᶠ u in atTop, FormAlgebra D u := by
  obtain ⟨C, C0, h⟩ := norm_le_killing_pairing D.mem
  obtain ⟨K, K0, k⟩ := exists_mulVec_norm_bound (killingMatrix2 D.L ℝ)
  filter_upwards [eventually_ge_atTop ‖D.y₀‖, eventually_ge_atTop ((D.n * K + 1) * C)] with u a b
  refine ⟨fun i => (norm_le_pi_norm D.y₀ i).trans a, fun x m e l => ?_⟩
  have c : e ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x ≤ D.n * (K * ‖x‖) :=
    (Finset.sum_le_card_nsmul Finset.univ (fun i => e i * (killingMatrix2 D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (l i)).trans ((norm_le_pi_norm (killingMatrix2 D.L ℝ *ᵥ x) i).trans (k x)))).trans_eq
      (by rw [Finset.card_fin, nsmul_eq_mul])
  have h1 := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right b (nonneg_of_mul_nonneg_right ((norm_nonneg x).trans (h x m)) C0)
  have : ‖x‖ ≤ -((u • D.y₀ + e) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith
  exact ⟨(norm_nonneg x).trans this, fun i => (norm_le_pi_norm x i).trans this⟩
theorem killing_pairing_condition_bound {D : Datum2} {R : ℕ} (h : isBoundedDatum D R) : PointedDifferentialAlgebra (A 150 R) (FormAlgebra D) := by
  have := everyAtom.real_equivalence_extension.hcLe3 h.1
  have : DomainSizeBound (hcLe3 h.1) D 0 := ⟨h⟩
  unfold FormAlgebra
  exact predicate_bound_of_prod_unit (hcLe3 h.1) 150
theorem exists_bounded_integral_vector {D : Datum2} {R b : ℕ} (h : isBoundedDatum D R) (l : A 153 R ≤ b) : EffectiveBounds3.boundedIntegralVector D b := by
  obtain ⟨a, c⟩ := (everyAtom.upperRay _ (Setup6.hundred_le_lam h.1)).1 _ (killing_pairing_condition_bound h) (eventually_low_gap_top D).frequently _ le_rfl
  have u : A 1 (A 150 R) * A 1 (A 150 R) + 1 ≤ b :=
    (Setup6.ad h.1 (Setup6.segmentProfile h.1 Setup6.A_comp_eq_add.le Setup6.A_comp_eq_add.le) (Setup6.constantLift h.1 (by decide))).trans l
  generalize A 1 (A 150 R) = N at a c u
  have e : ∀ i, |(round (N * D.y₀ i) : ℝ) - N * D.y₀ i| ≤ 1 := fun i => (abs_sub_comm _ _).trans_le ((abs_sub_round _).trans (by norm_num))
  refine ⟨fun i => round (N * D.y₀ i), fun i => ?_, fun x m => ?_⟩
  · have v := abs_add_le (N * D.y₀ i) ((round (N * D.y₀ i) : ℝ) - N * D.y₀ i)
    rw [add_sub_cancel, abs_mul, Nat.abs_cast] at v
    have w : |(round (N * D.y₀ i) : ℝ)| ≤ b :=
      (v.trans (add_le_add (mul_le_mul_of_nonneg_left (a i) N.cast_nonneg) (e i))).trans (by exact_mod_cast u)
    exact_mod_cast w
  · have v := c x m _ e
    rw [show ((N : ℝ) • D.y₀ + fun i => (round (N * D.y₀ i) : ℝ) - N * D.y₀ i) = countable_algebraicClosure_rat (matrixCentralizer fun i => round (N * D.y₀ i)) from
      funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer]] at v
    exact (pi_norm_le_iff_of_nonneg v.1).2 v.2
theorem uniform_integral_vector_bound : IntegralVectorBoundsFromDefinability := fun _ g _ _ R _ h l => exists_bounded_integral_vector h ((aLeM g (n := 99) (by omega) R).trans l)
end PureShimuraBounds2.Ackermann2.PolynomialGrowthEstimates
