/- Reading edition
Proves floor decomposition of reals modulo a period, a maximum principle for periodic
analytic functions on the upper half plane, and factoring an analytic function as a power
of the first coordinate times a nonvanishing factor.
-/

import P.PureShimura.P.PeriodicAnalyticDescentToPolydisc

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
open Complex Filter Topology Metric

theorem reduce2 {P : ℝ} (P0 : 0 < P) (x : ℝ) : ∃ (n : ℤ) (r : ℝ), 0 ≤ r ∧ r ≤ P ∧ x = P * n + r :=
  ⟨⌊x / P⌋, x - ⌊x / P⌋ * P, Int.sub_floor_div_mul_nonneg x P0, (Int.sub_floor_div_mul_lt x P0).le, by ring⟩

theorem norm_I_mul_le_of_periodic_bounded {f : ℂ → ℂ} {P T B S : ℝ} (P0 : 0 < P) (d : ∀ ζ, 0 ≤ ζ.im → DifferentiableAt ℂ f ζ ∧ ∀ n : ℤ, ‖f ((P * n : ℝ) + ζ)‖ = ‖f ζ‖)
    (b : ∀ ζ, T ≤ ζ.im → ‖f ζ‖ ≤ B) (s : ∀ x : ℝ, ‖f x‖ ≤ S) {t : ℝ} (t0 : 0 ≤ t) : ‖f (I * t)‖ ≤ S := by
  obtain ⟨B', hB⟩ := ((isCompact_closedBall (0 : ℂ) (P + T)).inter_right (isClosed_le continuous_const continuous_im)).exists_bound_of_continuousOn
    fun ζ h => (d ζ h.2).1.continuousAt.continuousWithinAt
  have g : ∀ ζ, 0 ≤ ζ.im → ‖f ζ‖ ≤ max B B' := fun ζ h => by
    rcases le_total T ζ.im with l | l
    · exact le_max_of_le_left (b ζ l)
    obtain ⟨n, r, hrNonneg, r1, e⟩ := reduce2 P0 ζ.re
    have e' : ζ = (P * n : ℝ) + (⟨r, ζ.im⟩ : ℂ) := Complex.ext e (zero_add _).symm
    rw [e', (d ⟨r, ζ.im⟩ h).2]
    exact le_max_of_le_right (hB _ ⟨mem_closedBall_zero_iff.2 ((norm_le_abs_re_add_abs_im _).trans
      (add_le_add ((abs_of_nonneg hrNonneg).trans_le r1) ((abs_of_nonneg h).trans_le l))), h⟩)
  have i : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ (I * z).im := fun z h => by rwa [I_mul_im]
  have hDiffRotated : DifferentiableOn ℂ (fun z => f (I * z)) {z | 0 ≤ z.re} := fun z h =>
    (DifferentiableAt.comp (f := fun z => I * z) z (d _ (i z h)).1 (differentiableAt_id.const_mul I)).differentiableWithinAt
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real (f := fun z => f (I * z)) (z := t)
    (hDiffRotated.mono (closure_minimal (s := {z : ℂ | 0 < z.re}) (fun z (h : 0 < z.re) => (h.le : 0 ≤ z.re)) (isClosed_le continuous_const continuous_re))).diffContOnCl
    ⟨0, two_pos, 0, .of_bound (max B B') (eventually_inf_principal.2 (.of_forall fun z h => ?_))⟩
    (isBoundedUnder_of_eventually_le ((eventually_ge_atTop 0).mono fun x h => g _ (i x h))) (fun x => ?_) t0
  · rw [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact g _ (i z (le_of_lt h))
  · have := s (-x)
    rwa [ofReal_neg, show -(x : ℂ) = I * (x * I) by rw [mul_left_comm, I_mul_I, mul_neg_one]] at this

theorem exists_factor_pow_analytic_nonvanishing {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E} (o : IsOpen Ω) {R : ℝ}
    {Θ : ℂ × E → ℂ} (a : AnalyticOnNhd ℂ Θ (ball 0 R ×ˢ Ω)) {p : ℂ × E} (hp : p ∈ ball (0 : ℂ) R ×ˢ Ω) (n : Θ p ≠ 0) :
    ∃ (r : ℕ) (H : ℂ × E → ℂ), AnalyticOnNhd ℂ H (ball 0 R ×ˢ Ω) ∧ (∀ p ∈ ball (0 : ℂ) R ×ˢ Ω, Θ p = p.1 ^ r * H p) ∧
      ∃ v ∈ Ω, H (0, v) ≠ 0 := by
  by_contra! z
  have k : ∀ r : ℕ, ∃ H : ℂ × E → ℂ, AnalyticOnNhd ℂ H (ball 0 R ×ˢ Ω) ∧ ∀ p ∈ ball (0 : ℂ) R ×ˢ Ω, Θ p = p.1 ^ r * H p := fun r => by
    induction r with
    | zero => exact ⟨Θ, a, fun p _ => by rw [pow_zero, one_mul]⟩
    | succ r ih =>
      obtain ⟨H, h1, h2⟩ := ih
      obtain ⟨H', h3, h4⟩ := EntrywiseAnalyticAt.Y.exists_analytic_factor_linear (isOpen_ball.prod o) (ContinuousLinearMap.fst ℂ ℂ E) (e := (1, 0)) rfl h1
        fun ⟨q, v⟩ m e => by obtain rfl : q = 0 := e; exact z r H h1 h2 v m.2
      exact ⟨H', h3, fun p m => by rw [h2 p m, h4 p m, pow_succ, mul_assoc]; rfl⟩
  have hRadiusPos := pos_of_mem_ball hp.1
  have s : ∀ H : ℂ × E → ℂ, AnalyticOnNhd ℂ H (ball 0 R ×ˢ Ω) → AnalyticOnNhd ℂ (fun q => H (q, p.2)) (ball 0 R) := fun H h q m =>
    AnalyticAt.comp (f := fun q => (q, p.2)) (h _ ⟨m, hp.2⟩) (analyticAt_id.prod analyticAt_const)
  refine n ((s Θ a).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected (mem_ball_self hRadiusPos)
    (analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun r => ?_)) hp.1)
  obtain ⟨H, h1, h2⟩ := k r
  exact (natCast_le_analyticOrderAt (s Θ a 0 (mem_ball_self hRadiusPos))).2 ⟨_, s H h1 0 (mem_ball_self hRadiusPos),
    mem_of_superset (ball_mem_nhds 0 hRadiusPos) fun q m => (h2 (q, p.2) ⟨m, hp.2⟩).trans (by rw [sub_zero, smul_eq_mul])⟩

end PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
