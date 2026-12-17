/- Reading edition
Compares iterated exponential towers with the Ackermann function at level four, bounds
iterates of a growth map at level five, and shows 65536 + g ≤ ack 5 (g + 14).
-/

import P.SpecialSubvarieties.E.ExplicitTowerConstantBounds
import P.Siegel.T.ThetaGaloisLevelAssembly
import P.Siegel.P.PairingBoxLowerBoundForReducedPoints
import P.Siegel.I.IntegralHullHeightBounds
import P.Siegel.A.AlgebraicHeightBoundHypotheses

set_option autoImplicit false

noncomputable section
namespace GrowthBounds.G
open Siegel2 Siegel2.N Matrix

theorem tower_le_ack_four2 (k x : ℕ) : slotDegree k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, tower_succ2, pow_add]
    have h1 : 2 ^ slotDegree k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ slotDegree k x = z at h1 ⊢
    omega

theorem iterate_le_ack_five2 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, E_succ]
    refine (tower_le_ack_four2 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem add_le_ack_five (g : ℕ) : 65536 + g ≤ ack 5 (g + 14) := by
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) le_rfl)
  have h3 := g.lt_two_pow_self
  rw [ack_three, add_assoc, pow_add]
  generalize 2 ^ g = y at h3 ⊢
  omega

theorem main_theorem_of_inputs2 (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (routingDepth : AnalyticUniformization.RealSpanLieClosure) (hEstimate13 : AnalyticUniformization.hBetaLe5) (conn : AnalyticUniformization.FrameChartExistence) (analytic_arc_lie_bound : AnalyticUniformization.analyticArcLieAlgebraBound)
    (p1 : FrobeniusProjectiveFiltration.hMulBound6) : unipotentGrowth := by
  intro g M hM hd
  obtain ⟨baseData, hbase, hconj, hAuxBound, hrel⟩ := closure_subset2
  obtain ⟨R, hR, hg, hA⟩ : ∃ R, ScaleAtLeast65536 R ∧ g ≤ R ∧ E 4 R ≤ ack 5 (g + 99) := ⟨65536 + g, Nat.le_add_right _ _,
    Nat.le_add_left _ _, (iterate_le_ack_five2 (add_le_ack_five g) 4).trans (ack_le_ack le_rfl (by omega))⟩
  have hSmallDvdM : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M := fun a h0 h => (Nat.dvd_factorial h0 (h.trans hA)).trans hd
  have hEFourLeM : E 4 R ≤ M := hA.trans ((Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd))
  have bM : ScaleAtLeast65536 M := (hR.E 4).mono hEFourLeM
  have hGLeM : g ≤ M := (le_E_of_le 4 hg).trans hEFourLeM
  have hBasePos := siegelConstant_pos g
  have r1 := eight_mul_le_E_one hR hg
  have hBaseLeM : reduce2 g ≤ M := le_trans (by omega) ((up r1).trans hEFourLeM)
  have hProductDvdM : ∀ n, n ≤ E 1 R → admissibleThetaLevel g n * galoisThetaLevel g ∣ M := fun n hn => hSmallDvdM _ (Nat.mul_pos (admissibleThetaLevel_pos g n) (galoisThetaLevel_pos g))
    (up (j := 2) (E_comp 1 1 R ▸ parity_product_le_E_one (hR.E 1) (le_E_of_le 1 hg) (by omega) hn))
  obtain ⟨baseWitness, hBaseSpec, hBaseBound⟩ := hbase g (reduce2 g) M hBasePos hM ((dvd_mul_right _ _).trans (hProductDvdM _ (by omega)))
  obtain ⟨-, hScaledBaseSpec, -⟩ := hbase g (8 * reduce2 g) M (by omega) hM ((dvd_mul_right _ _).trans (hProductDvdM _ r1))
  have c0 : (0 : ℝ) < 1 / reduce2 g := by positivity
  rw [show (1 : ℝ) / ((8 * reduce2 g : ℕ) : ℝ) = 1 / reduce2 g / 8 by push_cast; ring] at hScaledBaseSpec
  have hL : GradingRep g M (admissibleFamilies g M) := ⟨hM, baseWitness, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((baseData g).1 τ hτ).imp fun γ h => (baseData g).2 _ h, pairing_box_lower_bound g _ c0, hScaledBaseSpec⟩
  have s1 := (hAuxBound g).2 M hM (hSmallDvdM _ (hAuxBound g).1 (auxFunction_le_E_four towerBounded_heightBound_size hR hg (error_bound_of_large hR)))
  have s2 := context_capacity_le towerBounded_heightBound_size bM hGLeM le_rfl (error_bound_of_large bM)
  have hRelSpec := (hrel g).2 M hM (hSmallDvdM _ (hrel g).1 (up (auxConstant_le_E_one hR hg)))
  have hRelLe : rel g M ≤ E 20 M := up (rel_binomial_map_le_norm_defect bM hGLeM le_rfl)
  have e1 : exists_scaled_trace_projection g (reduce2 g) ≤ E 20 M := up (scaledTraceProjection_le_E_one bM hGLeM hBaseLeM)
  have hSizeParamLe : heightCoefficient PolynomialHeightBounds.size g M ≤ E 20 M := up s2.1
  have hSizeLe : heightExponent2 PolynomialHeightBounds.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := le_E 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (low_le bM hGLeM le_rfl).2
  generalize E 20 M = b at hRelLe e1 hSizeParamLe hSizeLe h1 h2 ⊢
  generalize heightCoefficient PolynomialHeightBounds.size g M = A at s1 hSizeParamLe
  generalize heightExponent2 PolynomialHeightBounds.size g = B at s1 hSizeLe
  have e0 : (0 : ℝ) < exists_scaled_trace_projection g (reduce2 g) := Nat.cast_pos.2 (by unfold exists_scaled_trace_projection; positivity)
  have e2 : (exists_scaled_trace_projection g (reduce2 g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have hRecipBLe : 1 / (b : ℝ) ≤ 1 / exists_scaled_trace_projection g (reduce2 g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (low_le hR hg hg).1).trans hEFourLeM, ⟨h1, h2⟩, hSmallDvdM 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    GaloisActionOnDomainPoints.normalizedThetaGalois_of_conjugation l1 routing_lower_bound (fun L h h' => ?_) (hconj g) hM (hProductDvdM 1 (by omega)), AnalyticUniformization.analyticUniformization_of_grading hSum8 routingDepth hEstimate13 conn analytic_arc_lie_bound hL,
    ⟨(baseData g).1, (baseData g).2, hBaseLeM.trans h1⟩, hBaseSpec, fun τ hτ => ?_, fun τ k _ c₀ y k1_2 k2 hLower8 => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨k1_2, k2, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at k2
    exact ⟨k1_2, _, k2⟩
  · obtain ⟨⟨i, k1_2⟩, k2, hLower8⟩ := hBaseBound τ hτ
    refine ⟨⟨i, hRecipBLe.trans k1_2⟩, fun i => (k2 i).trans e2, fun T hT => (hLower8 T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hRecipBLe
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y k1_2 k2 hLower8).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 hSizeParamLe)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) hSizeLe) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, hOrderAux, evaluate2⟩ := hRelSpec.1 c
    exact ⟨P, p0, hOrderAux.mono hRelLe (pow_le_pow_right₀ one_le_two hRelLe), fun τ hτ s => evaluate2 s τ hτ⟩
  · obtain ⟨P, p0, hOrderAux, evaluate2⟩ := hRelSpec.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ hOrderAux).1.trans hRelLe), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hRelation3, ← det_transpose]
      exact evaluate2 s τ hτ

end GrowthBounds.G
