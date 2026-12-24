/- Reading edition
Converts bounded matrix witnesses into charts containing the given point and derives a
covering condition at the iterated growth scale.
-/

import P.SpecialPoints.C.ComplexityOfMatrixWitnessConditions
import P.SpecialPoints.F.FiveRationalWeightProjections

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.BoundedEquationFamily
open PureShimura2 PureShimura2.L PureShimura2.N.NilpotentOrbitDegeneration Matrix K Complex Filter Topology
open Siegel2 (intMatrixToReal2)
variable {D : Datum2} {R m : ℕ} {y : Vec2 D.n ℝ} {G : Fin m → SquareMatrix D.n ℤ}
variable (s : isBoundedDatum D R)
include s
theorem exists_bounded_chart_containing {r : ℕ} (l : r ≤ R) (h : productCoeff D r (R, y)) : ∃ a : D.NilpotentConeData, smallCols (A 60 R) a ∧ y ∈ a.set := by
  obtain ⟨m, G, ⟨-, w, hwSpec, ⟨G₀, hG0Bound⟩, g⟩, x, σ, t, a, b, c, d⟩ := h
  obtain ⟨π, p1, p2, hPiSpec⟩ := exists_bounded_weight_projections s hwSpec ⟨fun i j => (hG0Bound.1 i j).trans (Nat.cast_le.2 l), hG0Bound.2⟩
  obtain ⟨x₀, m0, -, E, T⟩ := hwSpec
  have hRPos : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = R * (D.n + 1) := ⟨_, rfl⟩
  have hQPos : 0 < Q := hQ ▸ by positivity
  choose p γ cartanForm_map_one complement_mul_add using fun j => exists_bounded_coeffs_det_ne_zero (Q • σ j)
  obtain ⟨N, hN⟩ : ∃ N : Fin m × Fin D.n × Bool → Vec2 D.n ℤ, N = fun k => G k.1 *ᵥ p k.1 k.2 := ⟨_, rfl⟩
  have n1 : ∀ k, countable_algebraicClosure_rat (matrixCentralizer (N k)) = intMatrixToReal2 (G k.1) *ᵥ fun i => (p k.1 k.2 i : ℝ) := fun k => funext fun i => by
    simp [hN, countable_algebraicClosure_rat, matrixCentralizer, intMatrixToReal2, mulVec, dotProduct]
  have hNMem : ∀ k, countable_algebraicClosure_rat (matrixCentralizer (N k)) ∈ PureShimura2.N.A.ev w 2 := fun k => let ⟨_, u, v⟩ := g k.1; u ((v.2 _).2 ⟨_, (n1 k).symm⟩)
  obtain ⟨m', e, t', li, t0, z⟩ := caratheodory_reduce (fun k => countable_algebraicClosure_rat (matrixCentralizer (N k))) _ (⇑(Fintype.equivFin _).symm)
    ((fun k => t k.1 * Q⁻¹ * γ k.1 k.2) ∘ (Fintype.equivFin _).symm) fun j => mul_nonneg (mul_nonneg (b _).1 (inv_pos.2 hQPos).le) (cartanForm_map_one _ _).1
  have hConeMem : ∀ u : Fin m' → ℝ, (∀ j, 0 ≤ u j) → TaggedIndex D R (∑ j, u j • countable_algebraicClosure_rat (matrixCentralizer (N (e j)))) := fun u u0 => by
    classical
    refine (congrArg (TaggedIndex D R) ?_).mp (d (fun k => (∑ j, if e j = k then u j else 0) * Q) (fun k => Q⁻¹ • fun i => (p k.1 k.2 i : ℝ)) fun k =>
      ⟨mul_nonneg (Finset.sum_nonneg fun j _ => ite_nonneg (u0 j) le_rfl) hQPos.le, fun i => ?_⟩)
    · simp only [mulVec_smul, n1, smul_smul, mul_inv_cancel_right₀ hQPos.ne', Finset.sum_smul]
      rw [Finset.sum_comm]
      simp
    · show |(R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i)| ≤ 1
      rw [show (R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i) = (p k.1 k.2 i - Q * σ k.1 i) / (D.n + 1) by rw [hQ]; field_simp, abs_div,
        abs_of_pos (a := (D.n + 1 : ℝ)) (by positivity)]
      exact div_le_one_of_le₀ ((cartanForm_map_one k.1 k.2).2 i) (by positivity)
  have cp : IsCompact (boundedLocus D R) ∧ boundedLocus D R ⊆ D.X := ⟨(isCompact_closedBall (0 : Vec2 D.n ℝ) R).of_isClosed_subset
    ((hermitianDomain_complexModel_eq_image D.mem).2.inter (isClosed_le continuous_norm continuous_const)) fun _ k => mem_closedBall_zero_iff.2 k.2, fun _ => And.left⟩
  have hEBound := fun j => hNMem (e j)
  refine ⟨⟨m', fun j => N (e j), _, cp, Fintype.linearIndependent_iff.2 fun u k j => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 li
    (fun j => u j) (funext fun i => by simpa [countable_algebraicClosure_rat, matrixCentralizer] using congrArg (Int.cast : ℤ → ℝ) (congrFun k i)) j), nilpotent_triple_products_vanish auxHeight_holds m0 T hEBound,
    pos' auxHeight_holds m0 T hEBound hConeMem PureShimura2.N.MatrixExponential.exp_properties, hFactorCond auxHeight_holds m0 T hEBound hConeMem domain_automorphism_properties3 PureShimura2.N.MatrixExponential.twistedKillingForm cp⟩, ⟨fun j i => ?_, ⟨R, Setup6.standardProductBasis le_rfl, rfl⟩,
      π, p1, fun j => p2 _ (hEBound j), hPiSpec⟩, t', t0, x, a, ?_⟩
  · have : DomainSizeBound (hcLe3 s.1) D 0 := ⟨s⟩
    have k : ∀ j i, |p (e j).1 (e j).2 i| ≤ ((R * (D.n + 1) * R + (D.n + 1) : ℕ) : ℤ) := fun j i => Int.cast_le (R := ℝ).1 (by
      have := (abs_sub_abs_le_abs_sub _ _).trans ((cartanForm_map_one (e j).1 (e j).2).2 i)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hQPos] at this
      push_cast
      rw [← hQ]
      linarith [mul_le_mul_of_nonneg_left (show _ ≤ (R : ℝ) from (b (e j).1).2 i) hQPos.le])
    refine le_trans ?_ (Nat.cast_le.2 (le_affineLineGrading_of_le (hcLe3 s.1) (D.n * (R * (R * (D.n + 1) * R + (D.n + 1)))) 60))
    obtain ⟨_, -, v, -⟩ := g (e j).1
    show |N (e j) i| ≤ _
    rw [hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun u _ => (abs_mul _ _).trans_le
      (mul_le_mul ((v i u).trans (Nat.cast_le.2 l)) (k j u) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul]))
  · show D.IsAdjointDomainShift (∑ j, (I * t' j) • fun i => (N (e j) i : ℂ)) x y
    rw [isAutomorphism_of_congruence fun j => N (e j)]
    refine (congrArg (fun Y => D.IsAdjointDomainShift (I • permutationTags Y) x y) (z.symm.trans ((Equiv.sum_comp (Fintype.equivFin _).symm
      fun k : Fin m × Fin D.n × Bool => (t k.1 * Q⁻¹ * γ k.1 k.2) • countable_algebraicClosure_rat (matrixCentralizer (N k))).trans ?_))).mpr c
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← inv_smul_smul₀ hQPos.ne' (σ j), complement_mul_add j]
    simp only [n1, mulVec_smul, mulVec_sum, Finset.smul_sum, mul_smul]
omit s
theorem bounded_chart_cover_of_growth {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : uniformLevelPointsInCusps (hxPolar F) := fun D R b s l y ⟨P, p, r⟩ => by
  have := everyAtom.real_equivalence_extension.hcLe3 s.1
  have : DomainSizeBound (hcLe3 s.1) D 0 := ⟨s⟩
  have : ∀ i j, levelPowerOperator (hcLe3 s.1) (P.1 i j).natAbs 0 := fun i j => .abs2 (p i j).1
  have : levelPowerOperator (hcLe3 s.1) (A 120 (A 47 R)) 167 := ⟨Setup6.A_comp_eq_add.le⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 s.1) (matrix_witness_predicate_complexity (bounded_datum_mono2 s (Setup6.standardProductBasis (j := 47) le_rfl)))).comp
  have c0 : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1))
  have hc : K.smallCols ℝ (hcLe3 s.1) (1 / R : ℝ) 9 := ⟨K.degreeBlock (hcLe3 s.1) 9⟩
  generalize (1 / R : ℝ) = c at r c0 hc
  have d : PointedDifferentialAlgebra (A 170 R) fun ρ : ℝ => ∀ y, D.IntegralChangeOfBasis P c y → productCoeff D (A 47 R) (ρ, y) := by
    unfold Datum2.IntegralChangeOfBasis Siegel2.LaurentPoly Matrix.IsSymm
    exact predicate_bound_at_level (hcLe3 s.1) 170
  exact (exists_bounded_chart_containing (bounded_datum_mono2 s (Setup6.standardProductBasis le_rfl)) (Setup6.ack_iterate_mono_index (by decide)) (real_eventual_of_bound (Setup6.hundred_le_lam s.1) d (eventually_bounded_chart_representation s p c0) (b := A 171 R) Setup6.A_comp_eq_add.le le_rfl y r)).imp
    fun a k => ⟨boundedCoordinates_mono k.1 (Setup6.A_comp_eq_add.le.trans ((A_iterate_le_iterate g R (i := 0) (k := 26)).trans (iterate_le_of_scale_le g l))), k.2⟩

end PureShimuraBounds2.ValuationMatrixBounds.BoundedEquationFamily
