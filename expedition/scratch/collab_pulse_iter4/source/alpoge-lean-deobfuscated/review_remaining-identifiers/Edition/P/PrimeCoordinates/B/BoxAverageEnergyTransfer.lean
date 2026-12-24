/- Reading edition
Shows that box sums and averages of bounded filtrations stay bounded and nearly commute
with evaluation. It also proves that minimizers are equivariant under renamings, and uses
averaging to bound the energy of shifted minimizers.
-/

module

public import P.PrimeCoordinates.P.PenalizedEnergyEvaluationBounds
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} {L : EvaluationTransfer M hM} {u : ℕ → Filtration2 L.S} {R D : ℝ}

theorem isBoundedBy_zero {S : Type*} [CompleteValuedLattice S] : IsBoundedBy (0 : Filtration2 S) 0 :=
  ⟨by simp [Filtration2.zero_step], fun _ ha => by simp [Filtration2.zero_step, not_le.2 ha]⟩

theorem eval_zero2 (L : EvaluationTransfer M hM) (s : K) : L.evalAt s 0 = 0 := by
  simpa only [zero_smul'] using L.evalAt_smul s 0 0

theorem penalty_zero (L : EvaluationTransfer M hM) : L.totalDegree2 0 = 0 := by
  simpa only [zero_smul', ENNReal.coe_zero, zero_mul] using L.totalDegree_smul 0 0

theorem box_sum_radius_and_height_le (hR : 0 ≤ R)
    (hu : ∀ l, IsBoundedBy (u l) R ∧ L.totalDegree2 (u l) ≠ ∞ ∧ (L.totalDegree2 (u l)).toReal ≤ D) (k : ℕ) :
    IsBoundedBy (boxSum u k) (k * R) ∧ L.totalDegree2 (boxSum u k) ≠ ∞ ∧
      (L.totalDegree2 (boxSum u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [boxSum, penalty_zero] using isBoundedBy_zero
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    have le : (k : ℝ) * R ≤ (k + 1 : ℕ) * R := by gcongr; simp
    have sum := height_box_finite_and_subadditive (ih.1.mono le)
      (r.mono (show R ≤ (k + 1 : ℕ) * R by push_cast; nlinarith)) ih.2.1 f
    simp only [boxSum]
    refine ⟨by simpa [add_mul] using ih.1.box r, sum.1, ?_⟩
    push_cast; linarith [sum.2, ih.2.2]

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem rms_eval_box_sum_error_le (hν : HasBoundedFibers ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, IsBoundedBy (u l) R ∧ L.totalDegree2 (u l) ≠ ∞ ∧ (L.totalDegree2 (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    rootMeanSquare (fun i => dist (L.evalAt (ν i) (boxSum u k)) (boxSum (fun l => L.evalAt (ν i) (u l)) k)) ≤
      k * ε := by
  induction k with
  | zero => simp [boxSum, eval_zero2, root_mean_square_const]
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    obtain ⟨r', f', d'⟩ := box_sum_radius_and_height_le hR hu k
    have hN : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans d
    have s : (L.totalDegree2 (boxSum u k)).toReal + (L.totalDegree2 (u k)).toReal ≤ N * D := by nlinarith
    have one := rms_eval_box_error_le (R := N * R) hν (by positivity) (r'.mono (by nlinarith))
      (r.mono (by nlinarith)) f' f hε₀ <| by
        nlinarith [mul_le_mul_of_nonneg_left s (by positivity : (0 : ℝ) ≤ 4 * π * N * R)]
    refine (root_mean_square_le_with_error le_rfl (fun _ => dist_nonneg) fun i => ?_).trans
      ((add_le_add (ih (by omega)) (add_le_add le_rfl one)).trans (by push_cast; linarith))
    have := dist_box_eq_of_compatible (L.evalAt (ν i) (boxSum u k)) (L.evalAt (ν i) (u k))
      (boxSum (fun l => L.evalAt (ν i) (u l)) k) (L.evalAt (ν i) (u k))
    rw [dist_self, add_zero] at this
    simp only [boxSum]
    linarith [dist_triangle (L.evalAt (ν i) (boxSum u k ⊞₂ u k))
      (L.evalAt (ν i) (boxSum u k) ⊞₂ L.evalAt (ν i) (u k))
      (boxSum (fun l => L.evalAt (ν i) (u l)) k ⊞₂ L.evalAt (ν i) (u k))]

theorem box_average_height_and_eval_error_le (hν : HasBoundedFibers ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, IsBoundedBy (u l) R ∧ L.totalDegree2 (u l) ≠ ∞ ∧ (L.totalDegree2 (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N)
    (hε₀ : 0 ≤ ε) (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) :
    L.totalDegree2 (boxAverage u N) ≠ ∞ ∧ (L.totalDegree2 (boxAverage u N)).toReal ≤ D ∧
    rootMeanSquare (fun i => dist (L.evalAt (ν i) (boxAverage u N)) (boxAverage (fun l => L.evalAt (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, f, d⟩ := box_sum_radius_and_height_le hR hu N
  have hEst := rms_eval_box_sum_error_le hν hπ hR hu hε₀ hε le_rfl
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [boxAverage, EvaluationTransfer.evalAt_smul, EvaluationTransfer.totalDegree_smul, dist_smul_smul2, root_mean_square_mul_of_nonneg (NNReal.coe_nonneg _)]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top f, ?_, ?_⟩
  · rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ pos]
  · rwa [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]

end Sums

variable {W : EquivariantModel K}

theorem exists_lifted_group_action (L : EvaluationTransfer W.M W.mass) (g : RenamingGroup) : ∃ Ψ : Filtration2 L.S → Filtration2 L.S,
    (∀ ζ s, L.evalAt s (Ψ ζ) = g • L.evalAt s ζ) ∧ (∀ ζ, L.totalDegree2 (Ψ ζ) ≤ L.totalDegree2 ζ) ∧
    (∀ ζ R, IsBoundedBy ζ R → IsBoundedBy (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : Filtration2 L.S),
      0 ≤ ϑ → L.IsStrictMinimizer ν ϑ z ζ → L.IsStrictMinimizer ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, ev, dg, range, min⟩ := L.lifted_endomorphisms_compatible (W.act.hom g) (W.act.hom g⁻¹) (W.hActDim g)
    (W.hActDim g⁻¹) fun A => by rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, ev, dg, range, min⟩

variable [W.IsDense] {Γ Δ : Type} {E : SampleDomain → Γ} {Z : SampleDomain → Δ}

omit [Infinite K] in
theorem independent_average_dist_sq_le {familySeq : ℕ → SampleDomain → Γ} {g : ℕ → RenamingGroup} (h : IndependentCopiesOver Z familySeq g) (hi : Indep (familySeq 0) Z)
    {x z : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 (familySeq 0) x) (hz : Invariant2 Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (boxAverage (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ norm2 (x ⊞₂ z) ^ 2 / N := by
  have fix : Invariant2 (pair2 Z (familySeq 0)) (x ⊞₂ z) := fixed_box (hx.mono fun _ _ e => congrArg Prod.snd e)
      (hz.mono fun _ _ e => congrArg Prod.fst e)
  have hStepN := (independent_copy_average_limits h fix).1 N hN₀
  rwa [proj_box_eq_of_indep hi (fun _ _ e => e) hN hx hz, stabilizer_proj_eq_of_fixed2 hz] at hStepN

theorem le_ack_five_factorial_add [Fintype Γ] (L : EvaluationTransfer W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x indexedWittVariables z : ι → W.M.F} {ξ : Filtration2 L.S} (hν : HasBoundedFibers ν π) (hπ : 0 ≤ π)
    (hTheta13 : 0 ≤ ϑ) (hR : 0 ≤ R) (hE : Uniform2 E) (hi : Indep E Z)
    (hx : ∀ i, InFixedPolar (x i) ∧ Invariant2 E (x i) ∧ dist (indexedWittVariables i) (x i) ≤ τ) (hz : ∀ i, Invariant2 Z (z i))
    (hA : ∀ i, norm2 (indexedWittVariables i ⊞₂ z i) ≤ A) (h : L.IsStrictMinimizer ν ϑ (fun i => indexedWittVariables i ⊞₂ z i) ξ) (hξ : IsBoundedBy ξ R)
    {N : ℕ} (hN : 0 < N) (hKappaNonneg7 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.totalDegree2 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.totalDegree2 ζ ≠ ∞ ∧
      L.penalizedEnergy ν ϑ z ζ ≤ L.penalizedEnergy ν ϑ (fun i => indexedWittVariables i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨familySeq, g, rfl, hGSpec⟩ := exists_shift_sequence_of_indep hE hi
  choose Ψ ev dg range _ using fun l => exists_lifted_group_action L (g l)
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  obtain ⟨fin, deg, fib⟩ := box_average_height_and_eval_error_le (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  simp only [ev, dist_comm (L.evalAt _ _)] at fib
  refine ⟨_, fin, ?_⟩
  have hValLe : rmsEvalDist L ν z (boxAverage (fun l => Ψ l ξ) N) ≤
      rmsEvalDist L ν (fun i => indexedWittVariables i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (root_mean_square_le_with_error (by positivity) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add le_rfl (add_le_add le_rfl fib))
    obtain ⟨n, f, d⟩ := hx i
    have move : dist (x i ⊞₂ z i) (indexedWittVariables i ⊞₂ z i) ≤ τ := by
      simpa [dist_comm] using (dist_box_eq_of_compatible (x i) (z i) (indexedWittVariables i) (z i)).trans
          (by simpa [dist_comm] using d)
    have hStepI := independent_average_dist_sq_le hGSpec hi n f (hz i) hN
    have hNormBoxLe : norm2 (x i ⊞₂ z i) ≤ A + τ := by
      linarith [norm_le_dist_add_norm (x i ⊞₂ z i) (indexedWittVariables i ⊞₂ z i), hA i]
    have first : dist (boxAverage (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := (abs_le_of_sq_le_sq'
      (hStepI.trans <| (div_le_div_of_nonneg_right (pow_le_pow_left₀ (normOf_nonneg _) hNormBoxLe 2)
        (Nat.cast_nonneg N)).trans hκ) hKappaNonneg7).2
    have second := dist_box_average_le (fun l => g l • (x i ⊞₂ z i)) (fun l => g l • L.evalAt (ν i) ξ) N
      (δ := τ + dist (indexedWittVariables i ⊞₂ z i) (L.evalAt (ν i) ξ)) (by positivity) fun l _ => by
        rw [_root_.dist_smul]; linarith [dist_triangle (x i ⊞₂ z i) (indexedWittVariables i ⊞₂ z i) (L.evalAt (ν i) ξ)]
    rw [dist_comm] at first
    linarith [dist_triangle4 (z i) (boxAverage (fun l => g l • (x i ⊞₂ z i)) N)
      (boxAverage (fun l => g l • L.evalAt (ν i) ξ) N) (L.evalAt (ν i) (boxAverage (fun l => Ψ l ξ) N))]
  have G := (minimizer_residual_and_height_le h hTheta13 hA).1
  rw [objective_eq_sq_div_two_add_penalty, objective_eq_sq_div_two_add_penalty]
  nlinarith [pow_le_pow_left₀ (root_mean_square_nonneg _) hValLe 2, mul_le_mul_of_nonneg_left deg hTheta13,
    mul_le_mul_of_nonneg_right G (by positivity : 0 ≤ τ + κ + ε)]
end AuxiliaryTheory.PrimeCoordinates.EventMeasure
