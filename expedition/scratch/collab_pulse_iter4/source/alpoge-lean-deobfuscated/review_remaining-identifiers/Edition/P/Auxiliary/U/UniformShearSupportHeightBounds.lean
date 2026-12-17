/- Reading edition
Introduces families of upper unipotent shears with constant range, height and norm, and
derives pairing sums and logarithmic height lower bounds for fiber points at coprime
integer pairs.
-/

module
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.BoundedRoots
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {k : ℕ}

structure UniformShearSupport (d : DegreeTheory A) (E : ArithmeticModel.IntegralSupportData A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  mappedLift : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, norm2 (E.z v).center2 = n₀

variable {E : ArithmeticModel.IntegralSupportData A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}

private theorem aux_pairing_at_one_eq_zero (y z : A.M.F) : A.valuationPairingSum 1 y z = 0 := by
  have h0 : ∀ ℓ : Nat.Primes, A.localValuationPairing ℓ 1 y z = 0 := fun ℓ => by
    simp only [ArithmeticModel.localValuationPairing, padicValInt.one, Nat.cast_zero, MetricCone.zero_smul2, IndexSet.center_zero, IndexSet.busemann_origin,
      mul_zero]
  simp only [ArithmeticModel.valuationPairingSum, h0, finsum_zero]

namespace UniformShearSupport

theorem eval_eq_fst_add_mul_snd (h : UniformShearSupport d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [ArithmeticModel.IntegralSupportData.u, h.mappedLift v]

theorem agreeOff (h : UniformShearSupport d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.IsAdapted (intPairToRat p) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : ((p.1 : ℤ) : ℚ) = 0 := congrArg Prod.fst h0
    exact h₁.ne' (by exact_mod_cast h1)
  · have pos : (0 : ℤ) < p.1 + (v : ℕ) * p.2 := by positivity
    have hq : (0 : ℚ) < p.1 + (v : ℕ) * p.2 := by exact_mod_cast pos
    simpa [LocalModels.Data2.ratio_scalar_descends, E.cast v, h.mappedLift v, intPairToRat] using hq.ne'

theorem sum_local_evaluations_le (h : UniformShearSupport d E ρ D₀ n₀) (hF : d.LocalEvaluationBounds C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (hCoprime21 : IsCoprime p.1 p.2) : ∑ v, A.valuationPairingSum (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) ≤
      A.valuationPairingSum p.1 (E.eval2 (intPairToRat p)) (E.z 0) +
        k * (ht p * n₀ * norm2 (E.eval2 (intPairToRat p)).center2 + evaluationError C (k + 1) ρ E.H) := by
  obtain ⟨-, hPointCondition, -⟩ := hF E ρ p (.triv A) h.range hCoprime21 (h.agreeOff h₁ h₂) (by simp [ArithmeticModel.LocalPointData.triv])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h.eval_eq_fst_add_mul_snd 0 p]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  gcongr
  refine (Finset.sum_le_sum fun v _ => (hPointCondition v).trans_eq (by rw [h.norm v])).trans_eq ?_
  simp [Finset.card_erase_of_mem, mul_add]

theorem sum_trivial_heights (h : UniformShearSupport d E ρ D₀ n₀) : ∑ v, d.adjustedD (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.adjustedD_triv, h.height]
end UniformShearSupport

theorem ht_nat_one {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by
  simp [ht, max_eq_left hu]
theorem ht_one_nat {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by
  simp [ht, max_eq_right hu]

theorem max_log_sub_log_abs_eq_zero {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  have le : (u : ℝ) ≤ |(m : ℝ)| := (by exact_mod_cast hm : ((u : ℤ) : ℝ) ≤ m).trans (le_abs_self _)
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log pos le))

theorem UniformShearSupport.fin (h : UniformShearSupport d E ρ D₀ n₀) (hF : d.LocalEvaluationBounds C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * norm2 (E.eval2 (intPairToRat (u, 1))).center2 ^ 2 - k * (Real.log u * n₀ * norm2 (E.eval2 (intPairToRat (u, 1))).center2) +
      d.D (E.eval2 (intPairToRat (u, 1))) - (k + 1) * D₀ - (k + 1) * evaluationError C (k + 1) ρ E.H ≤
    A.valuationPairingSum u (E.eval2 (intPairToRat (u, 1))) (E.z 0) := by
  have hu1 : 1 ≤ u := by omega
  have h₁ : (0 : ℤ) < ((u : ℤ), (1 : ℤ)).1 := by
    simp only
    omega
  have hCoprime21 : IsCoprime ((u : ℤ), (1 : ℤ)).1 ((u : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  obtain ⟨low, -, -⟩ := hF E ρ ((u : ℤ), 1) (.triv A) h.range hCoprime21 (h.agreeOff h₁ one_pos)
    (by simp [ArithmeticModel.LocalPointData.triv])
  have up := h.sum_local_evaluations_le hF h₁ one_pos hCoprime21
  have hSumZero : ∑ v, max (ht ((u : ℤ), 1) - Real.log |((E.u v ((u : ℤ), 1) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [ht_nat_one hu1, h.eval_eq_fst_add_mul_snd]
      exact max_log_sub_log_abs_eq_zero hu1 (by simp)
  rw [hSumZero, h.sum_trivial_heights, d.adjustedD_triv, ht_nat_one hu1] at low
  rw [ht_nat_one hu1] at up
  linarith

theorem UniformShearSupport.inf2 (h : UniformShearSupport d E ρ D₀ n₀) (hF : d.LocalEvaluationBounds C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * norm2 (E.eval2 (intPairToRat (1, u))).center2 ^ 2 - k * (Real.log u * n₀ * norm2 (E.eval2 (intPairToRat (1, u))).center2) +
      d.D (E.eval2 (intPairToRat (1, u))) - (k + 1) * D₀ - (k + 1) * evaluationError C (k + 1) ρ E.H ≤
    d.laurentVolumeCorrection (E.eval2 (intPairToRat (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have hu1 : 1 ≤ u := by omega
  have h₂ : (0 : ℤ) < ((1 : ℤ), (u : ℤ)).2 := by
    simp only
    omega
  have hCoprime21 : IsCoprime ((1 : ℤ), (u : ℤ)).1 ((1 : ℤ), (u : ℤ)).2 := isCoprime_one_left
  have hEntryZeroEqOne : E.mappedLift 0 = 1 := by rw [h.mappedLift, Matrix.one_fin_two]; simp
  obtain ⟨-, -, hUnitCondition⟩ := hF E ρ ((1 : ℤ), u) (.triv A) h.range hCoprime21 (h.agreeOff one_pos h₂)
    (by simp [ArithmeticModel.LocalPointData.triv])
  have low := hUnitCondition 0 hEntryZeroEqOne (by simp only [Int.natAbs_one, Int.natAbs_natCast]; omega)
  have up := h.sum_local_evaluations_le hF one_pos h₂ hCoprime21
  have hSumZero : ∑ v with v ≠ 0, max (ht ((1 : ℤ), (u : ℤ)) - Real.log |((E.u v ((1 : ℤ), u) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v hVMem => by
      have v1 : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 hVMem).2 (Fin.ext (by simp [e]))
        omega
      rw [ht_one_nat hu1, h.eval_eq_fst_add_mul_snd]
      exact max_log_sub_log_abs_eq_zero hu1 (by simp only; nlinarith)
  have x : ((((1 : ℤ), (u : ℤ)).2 : ℚ) / (((1 : ℤ), (u : ℤ)).1 : ℚ)) = (u : ℚ) := by simp
  rw [hSumZero, h.sum_trivial_heights, d.adjustedD_triv, ht_one_nat hu1, x] at low
  rw [ht_one_nat hu1, aux_pairing_at_one_eq_zero] at up
  linarith

end AuxiliaryTheory.GrowthScaleModels.BoundedRoots
