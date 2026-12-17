/- Reading edition
Shows that, under the assumed expansion and divisibility hypotheses, every point of the
domain has some coordinate selection whose Wronskian determinant does not vanish there.
-/

import P.SpecialPoints.H.HomogeneousRelationDerivativeRows

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
open PureShimura2 Matrix MvPolynomial Filter Topology ModelValuationsAndHeights.K
open W (domainComplexDimension reindexRat directionalDeriv)
open scaleFactor5 (isChartAnalyticAt)
variable {D : Datum2} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {y : Vec2 D.n ℝ}
  {u : Vec2 D.n ℝ → σ → ℂ} {η : Vec2 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : Vec2 D.n ℝ → ℂ}
variable (c : complementDigitSum D β cd)
include c
theorem theta_tangent_eq_zero_of_proportional (hDistLe6 : ThetaBaseExistence) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (W : HasLocalProductExpansion.LaurentPoly D M η w) (m : y ∈ D.X) : ∃ I, PureShimura2.W.directionalJetDet D β (fun x => η x ∘ I) y ≠ 0 := by
  refine exists_det_ne_zero_of_trivial_kernel (fun i => row β (η · i) y) fun ξ h => ?_
  obtain ⟨r', θ, 𝒯, B⟩ := hDistLe6 D M M0 hCubeMul
  obtain ⟨k, hFull⟩ := B.full
  obtain ⟨o, n : θ y o ≠ 0⟩ := Function.ne_iff.1 (B.model.ne y m)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero W.1.ne'
  have G := homogeneous_pow3 (homogeneous_coefficients_coord hFull o) w
  have e : ∀ l, ξ 0 * k * (θ y o ^ w * θ y l) + (θ y o ^ w * ∑ a, ξ a.succ * directionalDeriv D (β a) (θ · l) y +
      θ y l * ∑ a, ξ a.succ * directionalDeriv D (β a) (θ · o ^ w) y) = 0 := fun l => by
    obtain ⟨Q, hDefinable, hIsFormula⟩ := (W.2 k _).1 (Nat.succ_mul w k ▸ homogeneous_mul G (homogeneous_coefficients_coord hFull l))
    have := congrArg (· ⬝ᵥ ξ) (sum_pderiv_smul_row_eq_cons c (fun i => (homogeneous_coefficients_coord W i).1.1) hDefinable m)
    simp only [sum_dotProduct, smul_dotProduct, h, smul_zero, Finset.sum_const_zero, ← c.derivation_congr hIsFormula m, ← hIsFormula y m,
      c.posDef_map_mul G.1.1 (homogeneous_coefficients_coord hFull l).1.1 m] at this
    rw [dotProduct, Fin.sum_univ_succ] at this
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (by rw [Fin.cons_zero]; ring) (Finset.sum_congr rfl fun a _ => by rw [Fin.cons_succ]; ring)
  suffices t : Fin.tail ξ = 0 by
    have t' : ∀ a : Fin (domainComplexDimension D), ξ a.succ = 0 := congrFun t
    exact funext (Fin.cases (by simpa [t', n, hFull.1.ne'] using e o) t')
  by_contra t
  obtain ⟨ε, e0, e1⟩ := Metric.eventually_nhds_iff_ball.1 (Tendsto.eventually (f := fun s : ℂ => cd y + s • Fin.tail ξ)
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)) (c.op.eventually_mem (c.inv y m).1))
  obtain ⟨v, hvDef⟩ : ∃ v, v = (ε : ℂ) • Fin.tail ξ := ⟨_, rfl⟩
  have v0 : v ≠ 0 := hvDef ▸ smul_ne_zero (by simpa using e0.ne') t
  have a1 : ∀ s ∈ Metric.ball (0 : ℂ) 1, cd y + s • v ∈ ModelValuationsAndHeights.SampleDomain D β := fun s q => by
    rw [hvDef, smul_smul]
    exact e1 _ (by simpa [abs_of_pos e0] using mul_lt_of_lt_one_left e0 (mem_ball_zero_iff.1 q))
  have a2 : ∀ i, ∀ s ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (ModelValuationsAndHeights.point2 D β (cd y + s • v)) i = (∑ a, cd y a • β a) i + s * (∑ a, v a • β a) i :=
    fun i s q => by
      rw [← c.co _ (c.mem _ (a1 s q)).1, (c.mem _ (a1 s q)).2]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have := B.theta_tangent_eq_zero_of_proportional (fun s => ModelValuationsAndHeights.point2 D β (cd y + s • v)) ⟨fun i => DifferentiableOn.congr (by fun_prop) (a2 i), fun s q => (c.mem _ (a1 s q)).1,
    1 / 2, by simp; norm_num, fun z => v0 (by
      have := ((c.mem _ (a1 _ (by simp; norm_num))).2.symm.trans (congrArg cd z)).trans (c.mem _ (a1 0 (by simp))).2
      simpa using this)⟩ (-ε * (ξ 0 * k + (∑ a, ξ a.succ * directionalDeriv D (β a) (θ · o ^ w) y) / θ y o ^ w)) fun l => by
    have d1 := ((c.hAnalytic2 (homogeneous_coefficients_coord hFull l).1.1 _ (c.inv y m).1).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (cd y)) (by simp)).deriv
    refine d1.trans ?_
    rw [one_smul, zero_smul, add_zero, (c.inv y m).2, hvDef, map_smul, pi_eq_sum_univ' (Fin.tail ξ), map_sum]
    simp only [map_smul, ← c.coordinateTransformDerivatives (homogeneous_coefficients_coord hFull l).1.1 m, smul_eq_mul, Fin.tail]
    have := div_mul_cancel₀ (∑ a, ξ a.succ * directionalDeriv D (β a) (θ · o ^ w) y) (pow_ne_zero w n)
    exact mul_left_cancel₀ (pow_ne_zero w n) (by linear_combination ε * e l + ε * θ y l * this)
  refine v0 (funext (Fintype.linearIndependent_iff.1 c.bs.1 v (funext fun i => Eq.trans ?_ (this i))))
  rw [EventuallyEq.deriv_eq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) (a2 i))]
  simp
end PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
