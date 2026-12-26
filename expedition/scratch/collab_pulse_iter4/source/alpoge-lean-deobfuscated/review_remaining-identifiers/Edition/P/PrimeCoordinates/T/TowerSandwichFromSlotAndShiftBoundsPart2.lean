/- Reading edition
Bounds norms of scaled tower levels by 2λ times the scale parameter, then combines slot
and shift-propagation hypotheses to produce sandwich bounds with error 5ε for projected
shifted points.
-/

module
public import P.PrimeCoordinates.H.HighLowApproximationBoundsPart2
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.P.ProjectedShiftApproximatesNextLevelPart2
public import P.PrimeCoordinates.U.UpperScaleNormBoundsAndLiftExistencePart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : ArithmeticCore.Scales.ParameterSet s n C₀ p)
  {T : TowerConstants2 W n s.lam (ArithmeticCore.Scales.etaOfScale s)} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
theorem _root_.ArithmeticCore.Scales.norm_level_partition_le {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : norm2 (s.lambdaNNReal • partitionValue W E) ≤ s.lam * (ArithmeticCore.Scales.constT s) := by
  rw [normOf_smul, h.coe_level_param]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.t_lower_bound])).2 h.eventually_lam_pos.le
  rw [normFromZero_partitionElement_sq hE.1, hE.H, ZMod.card]
  exact h.hLogLeSq
include hj
omit [W.IsDense] in
theorem _root_.ArithmeticCore.Scales.norm_scaled_G_le {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : norm2 (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j E) ≤ 2 * s.lam * (ArithmeticCore.Scales.constT s) := by
  rw [normOf_smul]
  refine mul_le_mul h.upper_scale_bounds.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.t_lower_bound])).2 (normOf_nonneg _)
    (by linarith [h.eventually_lam_pos])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.G_norm_sq_and_gaussian_moments j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.variance_le_two, h.scaled_linear_term_le_fourth_pow, h.t_lower_bound]
omit [W.IsDense] in
theorem _root_.ArithmeticCore.Scales.norm_tower_q_le {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : norm2 (T.q j E) ≤ 2 * s.lam * (ArithmeticCore.Scales.constT s) := by
  refine (T.q_norm_le j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.eventually_lam_pos]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.t_lower_bound], by nlinarith [h.scaled_linear_term_le_fourth_pow, h.t_lower_bound]⟩
theorem _root_.ArithmeticCore.Scales.exists_sandwich_of_slot_and_shift_bounds {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (hPowLe23 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * (ArithmeticCore.Scales.constT s)) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (SampleDomain → ZMod q) → W.M.F} {X : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'}
    (hS : TaggedSlotIndex T j δ yo) (hP : TowerShiftBounds T j δ (2 * q') yo) (hu : Uniform2 (pair2 X X')) {E₀ : SampleDomain → ZMod (p ^ n)}
    (hNondegEZero : Uniform2 E₀) (hEZeroIndep : prob (fun ω => E₀ ω ≠ project2 _ (lift2 X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (hWitness : norm2 (fixedProj (stabilizerProj X' (ρ • yo X ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X (lift2 X'))))) ≤ δ) :
    ∃ yh, TowerSandwichBounds T j (5 * ε) yh ∧
      ∀ E, PrimePowerApproximation s E (lift2 X') → dist (stabilizerProj X' (ρ • yo X ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X (lift2 X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨hDet, -, iX⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨hRoundFour, hRoundFourAux⟩ := h.exists_rounded_average 4
  obtain ⟨hRound, hRoundAux⟩ := h.exists_rounded_average 3
  have hRhoBound : (1 : ℝ) ≤ ρ := hρ
  have hDeltaLe : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) hRhoBound
  have hRhoLe : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have hqNonneg : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * (ArithmeticCore.Scales.constT s) := mul_nonneg h.eventually_lam_pos.le (by linarith [h.t_lower_bound])
  have hlt' : s.lam * (ArithmeticCore.Scales.constT s) ≤ ρ * (s.lam * (ArithmeticCore.Scales.constT s)) := le_mul_of_one_le_left hlt hRhoBound
  have eqv : Eqv (projectedShift s.lambdaNNReal ρ yo : (SampleDomain → ZMod (p ^ n)) → W.M.F) := projected_shift_equivariant2 s.lambdaNNReal ρ hS.eqv
  have up := projected_shift_approx_le_partition hj hS.eqv hP (by linarith) s.lambdaNNReal ρ
  obtain ⟨E₁, hE1Prop, hIndepPair, hErrorBound⟩ := exists_indep_coupling_le_error (V := project2 (p ^ n) (lift2 X')) iX.symm (by prove_determined_by) hNondegEZero
  replace hErrorBound := hErrorBound.trans hEZeroIndep
  have d₁ := ArithmeticCore.Scales.dist_proj_to_projected_shift_le hj h hS (ρ := ρ) hq hP (by linarith [h.prime_pow_le_succ]) (by linarith) hDet hE1Prop hIndepPair.symm
    (hErrorBound.trans (by linarith))
  have hν : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → norm2 (fixedProj (projectedShift s.lambdaNNReal ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [fixed_proj_eq_of_equivariant eqv hE hE1Prop]
    refine (norm_global_proj_le_add_dist _ _).trans ((add_le_add hWitness ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := ArithmeticCore.Scales.approx_next_level_of_projected_shift hj h hS hPowLe23 hρ (D := 3 * ρ * s.lam * (ArithmeticCore.Scales.constT s)) (fun E E' hE hRenamed => by
    refine (norm_box_le_add _ _).trans ?_
    rw [normOf_smul]
    linarith [ArithmeticCore.Scales.norm_level_partition_le (W := W) h hRenamed, mul_le_mul_of_nonneg_left (ArithmeticCore.Scales.norm_tower_q_le (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam)
    (h.upper_scale_bounds.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) hRhoBound)) up
    (fun E E' hE => by simpa only [mul_smul] using projected_shift_line_dist_le hj hS.eqv hP (by linarith) s.lambdaNNReal ρ hE)
    (D := 3 * ρ * s.lam * (ArithmeticCore.Scales.constT s)) (fun E E' hE hRenamed => by
      refine (norm_box_le_add _ _).trans ?_
      rw [mul_smul, normOf_smul ρ]
      linarith [show norm2 (s.lam.toNNReal • partitionValue W E) ≤ _ from ArithmeticCore.Scales.norm_level_partition_le h hE,
        mul_le_mul_of_nonneg_left (ArithmeticCore.Scales.norm_scaled_G_le (T := T) h hj hRenamed) ρ.coe_nonneg]) hν
  refine ⟨projectedShift s.lambdaNNReal ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := controlled_approx_of_same_point h.two_le_J h.log_card_prime_power_le_J eqv up hE1Prop hE.1
    ((event_measure_le_add_of_imp_or hErrorBound hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.four_mul_scale_bound_le_one (ϱ := s.lambdaNNReal) (by rw [h.coe_level_param]; linarith [h.eventually_lam_pos])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
