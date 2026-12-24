/- Reading edition
Combines auxiliary hypotheses on levels and reduction with Ackermann function comparisons
to establish a uniform bound for the genus-dependent constants.
-/

import P.SpecialPoints.U.UniformConstantBoundHypotheses
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.AdditionalResults.T.TowerAndAckermannComparisons
import P.Siegel.D.DerivedSubalgebraLatticeIndexBound
import P.Siegel.E.ExplicitEstimateStatements

set_option autoImplicit false
namespace PureShimuraBounds2.UniformConstantBounds
open Siegel2 GrowthBounds

theorem ack_iterate_bound {x : ℕ} : ack 5 (x + 999) ≤ A 2 x ∨ x < 999 := (lt_or_ge x 999).symm.imp_left fun h => by
  have : x + 999 ≤ ack 6 x := le_trans (by nlinarith [Nat.pow_le_pow_right (show 0 < x by omega) (show 2 ≤ x by omega)]) (Setup6.intStep x)
  exact ack_le_ack (by decide) this
theorem tower_le_ack_of_index_le_four_hundred {x : ℕ} (B : ScaleAtLeast65536 x) {k : ℕ} (h : k ≤ 400 := by decide) : E k x ≤ A 2 x :=
  ((iterate_le_ack_five (lt_ack_right 5 x).le k).trans (ack_le_ack le_rfl (by omega))).trans (ack_iterate_bound.resolve_right (not_lt.2 (le_trans (by decide) B)))
theorem uniform_genus_bound_of_auxiliaries (mem_admissible_iff : ∀ g M, 0 < M → ∀ T, T ∈ admissibleFamilies g M ↔ Siegel2.uniformHeightOrSubspace.IsCharacteristicCover T) (good : unipotentGrowth) (exists_scheme_bound_of_orthogonality : KernelAndDescentFromGrowthBounds) (eqn : ThetaRatioEquationsFromGrowthBounds) (htBound6 : algebraicRelationHeightBound) (assemble_relation_input_bundle : torsionLevelFromDescentBounds)
    (defectIdeal : DerivedSubalgebraIndexBound) (n1 : ExplicitWeightedInverseBound) (hPeriod2 : ExplicitReducedMetricBounds) (hPeriod3 : ExplicitIntegerTraceBound) : UniformGenusBound := fun g R B h => by
  have hM : 0 < 3 * GrowthBounds.level2 g := mul_pos three_pos (Nat.factorial_pos _)
  have m : 3 * GrowthBounds.level2 g ≤ A 4 R := Setup6.segmentProfile B (Setup6.constantLift B (by decide)) (Setup6.toPoint2 B ((ack_le_ack le_rfl (by omega)).trans
    (ack_iterate_bound.resolve_right (not_lt.2 (le_trans (by decide) B)))))
  have d3 : 3 ∣ 3 * GrowthBounds.level2 g := dvd_mul_right _ _
  have hGood := good g _ hM (dvd_mul_left _ _)
  generalize 3 * GrowthBounds.level2 g = M at *
  have hEBound : E 20 M ≤ A 6 R := ((E_mono 20 m).trans (tower_le_ack_of_index_le_four_hundred (Setup6.hundred_le_lam B))).trans_eq Setup6.A_comp_eq_add
  generalize E 20 M = b at hGood hEBound
  have hWeighted := hGood.hundred_le_lam
  have u : ∀ {a k}, a ≤ E k b → k ≤ 400 → a ≤ A 9 R := fun p q =>
    Setup6.up ((p.trans ((E_mono _ hEBound).trans (tower_le_ack_of_index_le_four_hundred (Setup6.hundred_le_lam B) q))).trans_eq Setup6.A_comp_eq_add)
  obtain ⟨e1, e2⟩ := exists_scheme_bound_of_orthogonality g M b hGood
  have lv : Siegel2.uniformHeightOrSubspace.logT g M := ⟨dvd_trans ⟨4, rfl⟩ hGood.dvd, ⟨_, hGood.grading_rep, mem_admissible_iff g M hM⟩, hGood.is_galois_of_algebraic_alg_closed, _, e1⟩
  have t := htBound6 g M _ lv ⟨hGood.mono (le_E 30 b), e1, (eqn g M b hGood lv).mono (up le_rfl)⟩
  rw [E_comp] at t
  have c := assemble_relation_input_bundle g M _ (hWeighted.E _) (le_E_of_le _ hGood.le_bound) hM (le_E_of_le _ hGood.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) t
  rw [E_comp] at c
  have io : Fintype.card (SymplecticIndex g) ≤ E 1 b := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact le_E_one_of_Le hWeighted (.add (.pairSub hGood.le_bound) (.pairSub hGood.le_bound))
  have hInvPos : (0 : ℝ) < 1 / Siegel2.N.reduce2 g := one_div_pos.2 (by exact_mod_cast Siegel2.N.siegelConstant_pos g)
  obtain ⟨c₁, p1, hC1Spec⟩ := hPeriod2 g _ hInvPos b hWeighted hGood.le_bound (by rw [one_div, inv_inv]; exact_mod_cast hGood.red.2.2)
  obtain ⟨c₂, p2, s1⟩ := n1 (SymplecticIndex g) c₁ hC1Spec.1 _ (hWeighted.E 2) (up io) p1
  rw [E_comp] at p2
  have hMinPos := lt_min hC1Spec.1 s1.1
  obtain ⟨C, hCSpec, hCBound⟩ := hPeriod3 (SymplecticIndex g × SymplecticIndex g) _ (pow_pos hMinPos 2) _ (hWeighted.E 4) (by
    rw [Fintype.card_prod]; exact le_E_succ_of_Le hWeighted (.mul (.pairSub (up io)) (.pairSub (up io)))) (by
    rw [← inv_pow]
    refine real_le_E_succ_of_abs_le hWeighted (.pow (.pairSub (inv_pos.2 hMinPos).le ?_) .discriminant_estimates_le_bound)
    rcases min_choice c₁ c₂ with e | e <;> rw [e]
    exacts [real_le_E_of_le_E p1, p2])
  rw [E_comp] at hCSpec
  exact ⟨u io (by decide), ⟨M, Setup6.up m, hM, (Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3) (n := 4) (by decide) d3
    (dvd_trans ⟨16, rfl⟩ hGood.dvd) :), ⟨_, _, hGood.base⟩, hGood.is_galois_of_algebraic_alg_closed, _, u le_rfl (by decide), _, u le_rfl (by decide), c⟩,
    (defectIdeal g b hWeighted hGood.le_bound).imp fun _ p => ⟨u p.1 (by decide), p.2⟩, _, c₁, c₂, C,
    ⟨hInvPos, fun τ m => (hGood.red.1 τ m).imp fun _ => hGood.red.2.1 _⟩, hC1Spec, s1, hCBound, hCSpec.trans (Nat.cast_le.2 (u le_rfl (by decide)))⟩
end PureShimuraBounds2.UniformConstantBounds
