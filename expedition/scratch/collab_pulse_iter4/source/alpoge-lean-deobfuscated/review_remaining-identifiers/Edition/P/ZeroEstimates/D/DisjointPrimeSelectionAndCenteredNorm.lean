/- Reading edition
Selects disjoint prime divisors for box evaluations with controlled logarithmic and
pairing losses, then establishes a weighted lower bound for the centered squared norm.
-/

module

public import P.ZeroEstimates.B.BoxEvaluationHeightAndDivisorBounds
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

variable {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}

theorem exists_disjoint_prime_divisor_sets (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ primeLogWeight (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) y z ≤
        A.valuationPairingSum (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (norm2 z.center2 * norm2 y.center2) := by
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IntegralEvaluation.exists_disjoint_prime_factor_split (u := fun v => E.u v p)
    (fun v => IntegralEvaluation.u_ne_zero_of_adapted E hp v) (mul_nonneg (by norm_num) (log_two_mul_nat_nonneg2 E.H))
    (pairwise_exists_common_divisor_bound E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hiff, hQ⟩ := h v
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    fun ℓ hl => Finset.mem_union.mpr ((hiff ℓ).mp hl)
  have hu := IntegralEvaluation.u_ne_zero_of_adapted E hp v
  refine ⟨fun ℓ hl => (hiff ℓ).mpr (Or.inl hl), ?_, fun y z => ?_⟩
  · have := IntegralEvaluation.factor_log_sum_eq hs
    rw [Finset.sum_union hPQ] at this
    unfold primeLogWeight
    linarith
  · rw [ArithmeticModel.valuationPairing_eq_finite_sum hu y z _ hs, Finset.sum_union hPQ]
    have hQ' : -∑ ℓ ∈ 𝔔 v, A.localValuationPairing ℓ (E.u v p) y z ≤
        (∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ) * (norm2 z.center2 * norm2 y.center2) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro ℓ _
      have h1 := IntegralEvaluation.abs_localValuationPairing_le ℓ (E.u v p) y z
      have h2 := neg_le_abs (A.localValuationPairing ℓ (E.u v p) y z)
      linarith
    have hnn : 0 ≤ norm2 z.center2 * norm2 y.center2 := mul_nonneg dist_nonneg dist_nonneg
    have := mul_le_mul_of_nonneg_right hQ hnn
    linarith

theorem totalRadius_eq_mul_of_constant {R : ℕ} (hR : ∀ v, E.R v = R) : E.degree2 = k * R := by
  simp [LocalModels.Data2.degree2, hR]

theorem weighted_height_lower_bound (hp : E.IsAdapted (intPairToRat p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * norm2 (E.eval2 (intPairToRat p)).center2 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.degree2 ^ 2) +
      (E.degree2 + (E.eval2 (intPairToRat p)).mean2) * ∑ v, (E.R v - (E.z v).mean2) * ln v := by
  have hFiberFiltration := Filtration2.normOf_truncation_sq ((FiniteRankModel.lattice_unitDim_eq (M := A.M)).trans A.mass) (E.eval2 (intPairToRat p))
  have hPointEstimate := IntegralEvaluation.supportFiltration_degree_eq_sum E hp
  have hTotalRadiusEq : (E.degree2 : ℝ) = k * R := by exact_mod_cast totalRadius_eq_mul_of_constant E hR
  have hTotalRadiusCastEq : (E.degree2 : ℝ) = ∑ v, (E.R v : ℝ) := by simp [LocalModels.Data2.degree2]
  have ha : ∀ v, 0 ≤ (E.R v : ℝ) - (E.z v).mean2 ∧ (E.R v : ℝ) - (E.z v).mean2 ≤ 2 * R := by
    intro v
    have := IntegralEvaluation.abs_degree_le (E.int v)
    rw [abs_le, hR v] at this
    obtain ⟨h1, h2⟩ := this
    rw [hR v]
    constructor <;> linarith
  have hb : 0 ≤ (E.degree2 : ℝ) + (E.eval2 (intPairToRat p)).mean2 ∧ (E.degree2 : ℝ) + (E.eval2 (intPairToRat p)).mean2 ≤ 2 * E.degree2 := by
    have := IntegralEvaluation.abs_degree_le (IntegralEvaluation.supportFiltration_eval_boundedBy E hp)
    rw [abs_le] at this
    obtain ⟨h1, h2⟩ := this
    constructor <;> linarith
  have hsa : ∑ v, ((E.R v : ℝ) - (E.z v).mean2) = E.degree2 - (E.eval2 (intPairToRat p)).mean2 := by
    rw [Finset.sum_sub_distrib, hPointEstimate, hTotalRadiusCastEq]
  have hX : ∑ v, ((E.R v : ℝ) - (E.z v).mean2) * (t - δ v) ≤ ∑ v, ((E.R v : ℝ) - (E.z v).mean2) * ln v :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (ha v).1
  have hX' : ∑ v, ((E.R v : ℝ) - (E.z v).mean2) * (t - δ v) =
      t * (E.degree2 - (E.eval2 (intPairToRat p)).mean2) - ∑ v, ((E.R v : ℝ) - (E.z v).mean2) * δ v := by
    rw [← hsa, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hX'] at hX
  have hWeightedGapNonneg : 0 ≤ ∑ v, ((E.R v : ℝ) - (E.z v).mean2) * δ v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (ha v).1 (hδ v)
  have hY : ∑ v, ((E.R v : ℝ) - (E.z v).mean2) * δ v ≤ 2 * R * ∑ v, δ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ha v).2 (hδ v)
  have e1 := mul_le_mul_of_nonneg_left hX hb.1
  have e2 := mul_le_mul hb.2 hY hWeightedGapNonneg (by positivity)
  have hRadiusProductEq : (2 * (E.degree2 : ℝ)) * (2 * R * ∑ v, δ v) = 4 * k * R ^ 2 * ∑ v, δ v := by rw [hTotalRadiusEq]; ring
  rw [hFiberFiltration]
  nlinarith

end ZeroEstimates.BoxEstimates
