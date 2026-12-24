/- Reading edition
Proves the induction step for the degree of a basis. Growth of the graded span supplies the
dimension estimate, and the box bound controls the degree at the first qualifying level.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.C.CountingBoundsForPositiveWeights

set_option autoImplicit false
namespace UniformPoints2.BigradedPowerBounds.C
open UniformPoints2.C UniformBounds2

theorem joint_bound_of_volume_and_translation (hGrowth69 : UniformPoints2.C.GradedSpanGrowth) (translate_zero_set_propagation2 : UniformPoints2.C.DimensionGrowthBound) (one : UniformPoints2.C.BasisDegreeBoundOfBox) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.C.BasisDegreeInductionStep := by
  rintro n b hbMono hOneLeBZero ih k K _ _ _ _ fg σ _ _ z D coordForm _ μ l' toAnalyticToolkit interp rfl hMuNe hBoundsPull lw'
  classical
  obtain ⟨l, lw, least⟩ : ∃ l, Lw D μ l ∧ ∀ m, Lw D μ m → l ≤ m := ⟨_, Nat.find_spec (⟨l', lw'⟩ : ∃ l, Lw D μ l), fun m => Nat.find_min' _⟩
  obtain ⟨β, s0, s1⟩ : ∃ β : ℕ → ℕ, β 0 = 1 ∧ ∀ d, β (d + 1) = b d := ⟨fun d => d.casesOn 1 b, rfl, fun _ => rfl⟩
  have hBetaMono : Monotone β := monotone_nat_of_le_succ fun d => by
    cases d with
    | zero => rw [s0, s1]; exact hOneLeBZero
    | succ d => rw [s1, s1]; exact hbMono d.le_succ
  have hBetaPos : ∀ d, 0 < β d := fun d => (s0.ge.trans (hBetaMono d.zero_le) : 1 ≤ β d)
  rw [show ∏ d ∈ Finset.range (Fintype.card σ), b d = ∏ d ∈ Finset.range (Fintype.card σ + 1), β d by simp only [Finset.prod_range_succ', s0, s1, mul_one]]
  refine ⟨l, (le_or_gt l (2 * (32 * (Fintype.card σ + 3) ^ 3 * β (Fintype.card σ)))).elim (product_bound_of_last_weight_bound hBetaPos) fun hlGt => ?_, lw⟩
  obtain ⟨fgRatFunc, tb, hFixedSpec⟩ := cone2 fg coordForm.tb (interp trivial)
  obtain ⟨E, hESpec, -⟩ := (hDualDerivations k (RatFunc K) fgRatFunc (Option σ) _ tb).1
  obtain ⟨v1, J, hJSpec, g1, lo⟩ := hGrowth69 k K (RatFunc K) σ z D RatFunc.X E coordForm RatFunc.adjoin_X hESpec μ l hBoundsPull lw
  have hPowLe : ∀ c j, gradedSectionSpan D μ (RatFunc.X : RatFunc K) c ^ (j + 1) ≤ gradedSectionSpan D μ RatFunc.X ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j h => rw [pow_succ, add_one_mul (j + 1)]; exact (mul_le_mul' h le_rfl).trans (v1 _ _).2
  have hDenomPos : ∀ d, (0 : ℝ) < (4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) := fun d => Nat.cast_pos.2 (by have := hBetaPos d; positivity)
  refine count2 hBetaPos hJSpec lo (translate_zero_set_propagation2 k (RatFunc K) fgRatFunc hFixedSpec (Fintype.card σ + 1) (tb.cardinalMk_eq_trdeg.symm.trans (by simp)) (gradedSectionSpan D μ RatFunc.X (2 * l * J))
    (fun d => ((4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) : ℝ)⁻¹) (v1 _ 0).1 (fun e => ?_) g1 (fun d => inv_pos.2 (hDenomPos d))
    (fun d d' q => inv_anti₀ (hDenomPos d) (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hBetaMono q)))))) fun F d j N hFProp tr lt hBound boxFinset => ?_)
  · have := lo 1 one_pos
    rw [pow_one, e, finrank_bot, mul_zero, one_mul] at this
    exact (mul_pos lw.1 (pow_pos hJSpec _)).not_ge this
  rw [inv_mul_le_iff₀' (hDenomPos d), ← Nat.cast_mul, Nat.cast_le]
  rcases N.eq_zero_or_pos with rfl | hPos13
  · exact Nat.zero_le _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hBound.ne'
  obtain ⟨ι, hOneLeI, hAlphaLe, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3, hIterAck⟩, hIterAckFive⟩ := boxFinset
  obtain ⟨m, le, q⟩ := one k K (RatFunc K) σ z D RatFunc.X E coordForm RatFunc.adjoin_X hESpec μ l F toAnalyticToolkit (interp trivial) hMuNe hBoundsPull lw d (β d) ((j + 1) * (2 * l * J) / N + 1) ((j + 1) * (2 * l * J)) N hFProp tr
    (Nat.le_of_lt_succ lt) (hBetaPos d) (by rintro d' rfl; rw [s1]; exact ih d' (Nat.lt_of_succ_lt_succ lt)) (mul_pos hBound (mul_pos (mul_pos two_pos lw.1) hJSpec))
    ((Nat.lt_mul_div_succ _ hPos13).le.trans_eq (mul_comm _ _)) ⟨ι, hOneLeI, hAlphaLe, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3.trans (hPowLe _ j), hIterAck⟩, hIterAckFive⟩
  exact le_mul_of_div_lower_bound ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (hBetaMono (Nat.le_of_lt_succ lt)))).trans_lt hlGt) ((least m q).trans le)

end UniformPoints2.BigradedPowerBounds.C
