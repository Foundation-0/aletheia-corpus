/- Reading edition
Combines exponential decay estimates, normalization, upper bounds, chart bounds and size
data to derive the Jacobian minor bound, with an arithmetic lemma fitting constants under
a triple growth iterate.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.PureShimura.T.ThetaChartLocalInvertibilityProof
import P.PureShimura.C.ChartTranslationJacobianIdentity

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3
open PureShimura2 PureShimura2.Z Matrix Filter Topology Metric
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
open Siegel2.F (embed2)

theorem div_mul_one_add_le_one_of_le_exp_neg {a u : ℕ} {E μ b : ℝ} (a1 : 1 ≤ a) (hENonneg6 : 0 ≤ E) (hMuNonneg4 : 0 ≤ μ) (h : E ≤ a * Real.exp (-(μ / a))) (l : (u * (a * a) : ℕ) ≤ b) :
    E / b * (u * (1 + μ)) ≤ 1 := by
  have a2 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 a1
  have k : 1 + μ ≤ a * Real.exp (μ / a) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have := mul_le_mul h k (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [div_mul_eq_mul_div, mul_left_comm]
  push_cast at l
  exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_left this u.cast_nonneg).trans l) (le_trans (by positivity) l)
theorem jacobian_bound_assembly (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) {D : Datum2} {C : D.ThetaFamilyData} {R a u b : ℕ} (n : D.n ≤ a) (hRLe21 : R ≤ a) (a1 : 1 ≤ a) (idealUnit : a ≤ u)
    (u1 : a * (a * (1 + a) * (1 + a)) ≤ u) (hLeMul3 : (a * (1 + a)) ^ a ≤ u) (l : (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ b)
    (jac : ThetaJacobianLowerBound R a C) (nu : ThetaNormTwoSided a C) (up : ThetaNormCuspDecay a C) (ch : ChartsExistAndBounded D R a) (sz : QuadraticFormGrowthBounds D a) : ThetaChartAnalyticBound R b C := fun c hc x m t r hZero5 hInvLogPow => by
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨-, -, -, -, holomorphic⟩ := hFinMod D c
  obtain ⟨-, c1, -⟩ := (ch.2 c hc).2.2 x m.1
  obtain ⟨x0, x1, -⟩ := c.bij.2 x m.1
  have xa : ‖x‖ ≤ a := m.2.trans (Nat.cast_le.2 hRLe21)
  have y := hZero5.2 _ m.1
  obtain ⟨γ, g, -, -, -, e⟩ := up _ y
  have g' := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence g
  obtain ⟨s, hsFamily, mv⟩ : ∃ s, hasFamilySizeWithAdvice D s ∧ ∀ y, s *ᵥ y = act2 γ (t *ᵥ y) := ⟨_, Lattice5.familySize_mul (Lattice5.realAut_of_intAut g') hZero5, fun y => (mulVec_mulVec _ _ _).symm⟩
  have par : ∀ z ∈ D.X, ∀ i, embed2 (C.θ 3) i (t *ᵥ z) = embed2 (C.θ 3) i (s *ᵥ z) ∧ (C.θ 3 (s *ᵥ z) i ≠ 0 → C.θ 3 (t *ᵥ z) i ≠ 0) := fun z w i => by
    obtain ⟨q, q0, e⟩ := (B.sep _ (hZero5.2 _ w) _ (EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms g' (hZero5.2 _ w))).2 ⟨γ, g, rfl⟩
    rw [mv]
    exact ⟨funext fun j => by simp only [embed2, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ q0],
      fun z o => z (by rw [e, Pi.smul_apply, o, smul_zero])⟩
  have hAnalytic : ∀ t, hasFamilySizeWithAdvice D t → ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => C.θ 3 (t *ᵥ c.pt v) i) v := fun t hZero5 i v hWitness =>
    (((holomorphic _).1 (B.holomorphic i).1 _ (c.bij.2 _ (hZero5.2 _ (c.bij.1 v hWitness).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (Lattice5.chart_translation_jacobian D c t hZero5 v hWitness).1).congr
      ((c.op.1.eventually_mem hWitness).mono fun v hWitness => congrArg (C.θ 3 · i) (c.bij.2 _ (hZero5.2 _ (c.bij.1 v hWitness).1)).2.1)
  rw [← mv] at e
  have y' := hsFamily.2 _ m.1
  have ne := B.model.ne _ y'
  obtain ⟨i₀, -, hMaxNorm⟩ := Finset.univ.exists_max_image (fun i => ‖C.θ 3 (s *ᵥ x) i‖) ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have hPiNormLeMax := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => hMaxNorm i (Finset.mem_univ _)
  have one : ∀ i, ‖embed2 (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1 := fun i => by
    rw [(par x m.1 i₀).1]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (hMaxNorm i (Finset.mem_univ _)) (norm_nonneg _))
  obtain ⟨I, hI⟩ := jac c hc x m t i₀ hZero5 one ((par x m.1 i₀).2 (norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le hPiNormLeMax)))
  have hENonneg6 : 0 ≤ productNorm C (t *ᵥ x) := Lower.normalizedSize_nonneg
  have w := div_mul_one_add_le_one_of_le_exp_neg a1 hENonneg6 (norm_nonneg _) e (Nat.cast_le.2 l)
  have l' := (Nat.le_mul_of_pos_right _ (Nat.mul_pos a1 a1)).trans l
  have hRatioNonneg : 0 ≤ productNorm C (t *ᵥ x) / b := by positivity
  have hLeTrans := (le_mul_of_one_le_right hRatioNonneg (one_le_mul_one_add_norm (a1.trans (Nat.le_add_right _ _)))).trans w
  have p1 : 0 < bracket2 a x := growth_pos
  have p2 : 0 < bracket2 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x) := growth_pos
  have r1 : r ≤ ‖C.θ 3 (s *ᵥ x)‖ * (bracket2 a x)⁻¹ / (4 * bracket2 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) := by
    have k := pow_le_one₀ (n := a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) (by positivity) w
    have k1_2 : 4 * bracket2 a x ≤ bracket2 (4 * u) (s *ᵥ x) := le_trans (by push_cast; linarith [growth_le_of_norm_le xa hLeMul3]) (natCast_le_growth (by omega))
    have k2 := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left k1_2 p2.le).trans (growth_mul_le le_rfl)) (growth_pos (b := a) (y := s *ᵥ x)).le).trans
      (growth_mul_le le_rfl)
    rw [mul_pow] at k
    have hBoundChain := ((mul_le_mul (hInvLogPow.trans_le (pow_le_pow_of_le_one hRatioNonneg hLeTrans l')) k2 (mul_pos growth_pos (by positivity)).le (by positivity)).trans k).trans
      (nu _ y').2
    rw [mul_left_comm] at hBoundChain
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    exact le_of_eq_of_le (by ring) (le_of_mul_le_mul_left hBoundChain growth_pos)
  have k1_2 := fun v (hWitness : v ∈ ball (c.cd x) r) => Lower.analyticOnNhd_of_differentiableOn (F := fun v => C.θ 3 (s *ᵥ c.pt v)) (i₀ := i₀) (δ := (bracket2 a x)⁻¹)
    (P := bracket2 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) (v₁ := c.cd x) (differentiableOn_pi.2 fun i v hWitness =>
    (hAnalytic s hsFamily i v (c1 v (ball_subset_closedBall hWitness)).1).differentiableAt.differentiableWithinAt) (fun v hWitness => by
      obtain ⟨v1, v2⟩ := c1 v (ball_subset_closedBall hWitness)
      have v3 : ‖c.pt v‖ ≤ 1 + a := (norm_le_insert' _ x).trans ((add_comm _ _).trans_le (add_le_add (v2.trans
        ((mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hWitness).le p1.le).trans_eq (mul_inv_cancel₀ p1.ne'))) xa))
      refine (nu _ (hsFamily.2 _ (c.bij.1 v v1).1)).1.trans (growth_comp_le (a := u) ((pi_norm_le_iff_of_nonneg growth_pos.le).2 fun i =>
        (Lattice5.abs_mulVec_le ((sz.1 x m.1).2.2 s hsFamily.1) _ i).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 u1) (by positivity)).trans
          (linear_le_growth (y := s *ᵥ x) (a1.trans idealUnit))))) le_rfl)
      refine (mul_le_mul (Nat.cast_le.2 n) (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl xa)
        (by positivity)) a.cast_nonneg) v3 (norm_nonneg _) (by positivity)) (by positivity) a.cast_nonneg).trans_eq ?_
      push_cast; ring) (inv_pos.2 p1) (by rwa [x1]) (by rwa [x1]) ((mem_ball.1 hWitness).trans_le (by rw [x1]; exact r1))
  have k2 : ∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖embed2 (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3 := fun v hWitness =>
    have o := (c1 v (ball_subset_closedBall (k1_2 v hWitness).1)).1
    ⟨o, (par _ (c.bij.1 v o).1 i₀).2 (k1_2 v hWitness).2.1, (congrArg norm (par _ (c.bij.1 v o).1 i₀).1).trans_le (k1_2 v hWitness).2.2⟩
  have hALeB : a ≤ b := (Nat.le_add_right _ _).trans l'
  exact ⟨i₀, I, hInvLogPow.trans_le (pow_le_one₀ hRatioNonneg hLeTrans), one, fun v hWitness => analyticAt_pi_iff.2 fun p =>
    (hAnalytic t hZero5 _ v (k2 v hWitness).1).div (hAnalytic t hZero5 _ v (k2 v hWitness).1) (k2 v hWitness).2.1, k2, hInvLogPow.trans_le ((pow_le_pow_of_le_one hRatioNonneg hLeTrans hALeB).trans
      ((pow_le_pow_left₀ hRatioNonneg (div_le_div_of_nonneg_left hENonneg6 (Nat.cast_pos.2 a1) (Nat.cast_le.2 hALeB)) a).trans hI))⟩
theorem exists_auxiliary_tower_bound {a : ℕ} (h : 3 ≤ a) : ∃ u, a ≤ u ∧ a * (a * (1 + a) * (1 + a)) ≤ u ∧ (a * (1 + a)) ^ a ≤ u ∧
    (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ AlgebraicHeight.scale2^[3] a := by
  have l := AlgebraicHeight.scale_le_level_bound a
  have l1 := AlgebraicHeight.scale_le_level_bound (AlgebraicHeight.scale2 a)
  have hHeightBase := AlgebraicHeight.square_le_bound a
  have hTwicePow := AlgebraicHeight.twice_pow_le (x := a) (a := a + 2) (b := 4) le_rfl (by omega)
  have hTwicePowA := AlgebraicHeight.twice_pow_le (x := AlgebraicHeight.scale2 a) (a := a * (1 + a)) (b := a) (le_trans (Nat.mul_le_mul (by omega) (by omega))
    (hHeightBase.trans (Nat.le_add_right _ _))) (l.trans (Nat.le_add_right _ _))
  have hIterBound : _ ≤ AlgebraicHeight.scale2^[3] a := AlgebraicHeight.twice_pow_le (x := AlgebraicHeight.scale2 (AlgebraicHeight.scale2 a)) (b := 5) le_rfl (Nat.add_le_add_right (h.trans (l.trans l1)) 2)
  refine ⟨_, l.trans l1, le_trans (le_trans ?_ hTwicePow) l1, hTwicePowA, le_trans ?_ hIterBound⟩
  · rw [show (a + 2) ^ 4 = (a + 2) * ((a + 2) * (a + 2) * (a + 2)) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  · have := l.trans l1
    generalize AlgebraicHeight.scale2 (AlgebraicHeight.scale2 a) = u at this
    exact (Nat.mul_le_mul (Nat.add_le_add this (Nat.add_le_add_right (Nat.mul_le_mul (show _ ≤ 3 * u + 1 by omega) (Nat.add_le_add_right this 1)) _))
      (Nat.mul_le_mul this this)).trans (Nat.le.intro (k := u ^ 5 + 7 * u ^ 4 + 31 * u ^ 3 + 79 * u ^ 2 + 80 * u + 32) (by ring))
theorem jacobianBound_scale (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) {F : ℕ → ℕ} {S : Scheme2} (g : MonotoneWithAckermannLowerBound F) (jac : existsUnitJacobianMinor F S) (nu : FrameDeterminantBounds F S) (up : DimensionUltraproduct F S) (ch : PeriodCoordinateTopology F) (sz : QuadraticFormGrowthAtPeriodPoints F) :
    UniformThetaChartAnalyticBounds (hxPolar F) S := fun D R b s l => by
  have hRLe21 : R ≤ F R := J.ground_iterate_mono_count g zero_le_one R
  have B : ScaleAtLeast65536 (F R) := s.1.trans hRLe21
  obtain ⟨u, u0, u1, hLeMul3, huLast⟩ := exists_auxiliary_tower_bound (a := F R) (le_trans (by omega) B)
  exact jacobian_bound_assembly hFinMod (s.2.1.1.trans hRLe21) hRLe21 (le_trans (by omega) B) u0 u1 hLeMul3 (huLast.trans ((AlgebraicHeight.iterate_le_A_one_of_large B).trans
    ((A_iterate_le_iterate (i := 1) (k := 2) g R).trans (iterate_le_of_scale_le g l)))) (jac D R _ s le_rfl) (nu D R _ s le_rfl) (up D R _ s le_rfl) (ch D R _ s le_rfl)
      (sz D R _ s le_rfl)
end PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3
