/- Reading edition
Splits prime divisors into disjoint sets with controlled losses and combines disjoint
prime and adjusted section estimates to obtain global and local evaluation bounds.
-/

module

public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.R.RationalVolumeComparisonEstimates
public import P.Auxiliary.D.DisjointPrimeEvaluationEstimatesPart2
public import P.Auxiliary.I.IntegralEvaluationVolumeEstimates
public import P.Auxiliary.P.PrimeValuationLogBounds
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.D.DiscretizationAndSectionDefectEstimatesPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) (C : ℝ)
private theorem log_two_mul_nat_nonneg (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem _root_.ArithmeticCore.E.DegreeConstants.disjoint_prime_evaluation_bound {C : ℝ} (hC : 200 ≤ C) : d.DisjointPrimeEvaluationBound C := by
  intro k E p ν 𝔓 hc hp hd hν
  have hScaledRadiusLe := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.degree2 : ℝ)) (log_two_mul_nat_nonneg E.degree2))
  refine ⟨?_, fun v hWitness h => ?_⟩
  · have sum := IntegralEvaluation.val_sum_le_log_card d E ν hc hp hd hν (fun _ => 0) fun _ => IntegralEvaluation.eval_volume_le d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [primeLogWeight]
    linarith
  · have sum := IntegralEvaluation.val_sum_le_log_card d E ν hc hp hd hν _ fun _ => IntegralEvaluation.eval_volume_le_with_laurent d E hp hWitness h
    rw [IntegralEvaluation.sum_restrictedVolume_sub_eq_correction d (IntegralEvaluation.supportFiltration_eval_boundedBy E hp)] at sum
    simp only [primeLogWeight]
    linarith

section Branching
variable {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}

private theorem abs_entry_le_height (v : Fin k) (i j : Fin 2) : |E.mappedLift v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.mappedLift v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem one_le_height3 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.mappedLift v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((abs_entry_le_height E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem totalRadius_zero_or_lower_bounds : E.degree2 = 0 ∨ (1 : ℝ) ≤ E.degree2 ∧ (1 : ℝ) ≤ E.H := by
  refine E.degree2.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast one_le_height3 E v⟩

private theorem abs_mul_add_mul_le {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem log_abs_u_le_height_add (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast IntegralEvaluation.one_le_max_abs_of_coprime hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast one_le_height3 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    abs_mul_add_mul_le (abs_entry_le_height E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (abs_entry_le_height E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IntegralEvaluation.u_ne_zero_of_adapted E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)

private theorem pairwise_common_divisor_bound (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.mappedLift v 0 0 * E.mappedLift w 0 1 - E.mappedLift v 0 1 * E.mappedLift w 0 0 ≠ 0 := fun e => E.pairwise_first_rows_independent h <| by
    simp only [E.cast, intMatrixCast, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.mappedLift v 0 0 * E.mappedLift w 0 1 - E.mappedLift v 0 1 * E.mappedLift w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := abs_mul_add_mul_le (abs_entry_le_height E v 0 0) (abs_entry_le_height E w 0 1) (abs_entry_le_height E v 0 1)
      ((abs_neg _).trans_le (abs_entry_le_height E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IntegralEvaluation.dvd_det_of_dvd_linear_forms hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

private theorem exists_disjoint_eval_primes_with_log_bounds (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ primeLogWeight (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) y z ≤
        A.valuationPairingSum (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (norm2 z.center2 * norm2 y.center2) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IntegralEvaluation.exists_disjoint_prime_factor_split (IntegralEvaluation.u_ne_zero_of_adapted E hp)
    (mul_nonneg zero_le_two (log_two_mul_nat_nonneg E.H)) (pairwise_common_divisor_bound E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨decomp, mem, hBound⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IntegralEvaluation.factor_log_sum_eq all, Finset.sum_union decomp, primeLogWeight]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (IntegralEvaluation.abs_localValuationPairing_le ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [valuationPairing_eq_finite_sum (IntegralEvaluation.u_ne_zero_of_adapted E hp v) y z _ all, Finset.sum_union decomp]
    linarith [mul_le_mul_of_nonneg_right hBound (mul_nonneg (normOf_nonneg z.center2) (normOf_nonneg y.center2))]

variable {d C} in
private theorem AdjustedSectionDegreeBound.adjustedDegree_lower_at_twice_radius (h : d.AdjustedSectionDegreeBound C) (ν : LocalPointData A) :
    -∑ v, d.adjustedD ν (E.z v) - 4 * C * (E.degree2 ^ 2 * Real.log (2 * E.H) + E.degree2 ^ 2 * Real.log (2 * E.degree2)) ≤
      d.adjustedDegree2 ν (E.sectionSubmodule (2 * E.degree2)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases totalRadius_zero_or_lower_bounds E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

private theorem centered_norm_sq_weighted_lower (hp : E.IsAdapted (intPairToRat p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * norm2 (E.eval2 (intPairToRat p)).center2 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.degree2 ^ 2) +
      (E.degree2 + (E.eval2 (intPairToRat p)).mean2) * ∑ v, (E.R v - (E.z v).mean2) * ln v := by
  have degree2 : (E.degree2 : ℝ) = k * R := by simp [LocalModels.Data2.degree2, hR]
  have inner : t * (E.degree2 - (E.eval2 (intPairToRat p)).mean2) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mean2) * ln v := by
    rw [IntegralEvaluation.supportFiltration_degree_eq_sum E hp, LocalModels.Data2.degree2, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IntegralEvaluation.abs_degree_le (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IntegralEvaluation.abs_degree_le (IntegralEvaluation.supportFiltration_eval_boundedBy E hp))
  have hMulInner := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [Filtration2.normOf_truncation_sq (show mass2 (A.M.Sub Unit) = 1 from A.mass)]
  rw [degree2] at hMulInner range ⊢
  linarith
end Branching

theorem _root_.ArithmeticCore.E.DegreeConstants.evaluation_degree_bound_of_section_and_prime {C₁ C₂ C : ℝ} (indicatorWeight : d.AdjustedSectionDegreeBound C₁) (h₁ : 0 ≤ C₁) (star : d.DisjointPrimeEvaluationBound C₂) (h₂ : 0 ≤ C₂) (hC : 8 * C₁ + C₂ ≤ C) : d.EvaluationDegreeBound C := by
  intro k E p hc hp
  have low := indicatorWeight.adjustedDegree_lower_at_twice_radius E (LocalPointData.triv A)
  have main := (star E p (LocalPointData.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (norm2 (E.eval2 (intPairToRat p))))
  simp only [primeLogWeight, Finset.sum_empty, mul_zero, Finset.sum_const_zero, adjustedD_triv] at low main
  rw [← ht] at height
  rcases totalRadius_zero_or_lower_bounds E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogTwoH : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.degree2) := Real.log_le_log (by positivity) (by nlinarith)
  have hLogRadiusLe : Real.log (2 * E.degree2) ≤ Real.log (2 * E.H * E.degree2) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.degree2 : ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogTwoH (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left hLogRadiusLe (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogRadiusLe (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((log_two_mul_nat_nonneg E.degree2).trans hLogRadiusLe))]



theorem _root_.ArithmeticCore.E.DegreeConstants.evaluation_degree_bound {C : ℝ} (hC : 8 * 90 + 200 ≤ C) : d.EvaluationDegreeBound C :=
  ArithmeticCore.E.DegreeConstants.evaluation_degree_bound_of_section_and_prime d (indicatorWeight := ArithmeticCore.E.DegreeConstants.adjusted_section_degree_bound d (le_refl (90 : ℝ))) (h₁ := by norm_num) (star := ArithmeticCore.E.DegreeConstants.disjoint_prime_evaluation_bound d (le_refl (200 : ℝ))) (h₂ := by norm_num) hC

private theorem combined_errors_le_evaluationError {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ evaluationError C k R H := by
  have ResidueVector : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (log_two_mul_nat_nonneg H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (log_two_mul_nat_nonneg (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [evaluationError, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right ResidueVector (mul_nonneg h₁ X)]

theorem _root_.ArithmeticCore.E.DegreeConstants.local_bounds_of_section_and_prime {C₁ C₂ C : ℝ} (indicatorWeight : d.AdjustedSectionDegreeBound C₁) (h₁ : 0 ≤ C₁) (star : d.DisjointPrimeEvaluationBound C₂) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) : d.LocalEvaluationBounds C := by
  intro k E R p ν hR hc hp hν
  have degree2 : E.degree2 = k * R := by simp [LocalModels.Data2.degree2, hR]
  obtain ⟨𝔓, hd, share⟩ := exists_disjoint_eval_primes_with_log_bounds E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hlMem => hν ℓ hlMem v ((share v).1 ℓ hℓ)
  have low := indicatorWeight.adjustedDegree_lower_at_twice_radius E ν
  have err := degree2 ▸ combined_errors_le_evaluationError h₁ h₂ hC k R E.H
  have hLogTwoH := log_two_mul_nat_nonneg E.H
  have hProdLe : ∀ v, norm2 (E.z v).center2 * norm2 (E.eval2 (intPairToRat p)).center2 ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (IntegralEvaluation.norm_truncation_le (E.int v)) (IntegralEvaluation.norm_truncation_le (IntegralEvaluation.supportFiltration_eval_boundedBy E hp)) (normOf_nonneg _) (by positivity)
    rw [hR, degree2, Nat.cast_mul] at this
    linarith
  have hSumLe : ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) ≤
      ∑ v, A.valuationPairingSum (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hProdLe v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln hLogDiffLe : Fin k → ℝ, (∀ v, 0 ≤ hLogDiffLe v) →
      (∀ v, ht p - hLogDiffLe v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * norm2 (E.eval2 (intPairToRat p)).center2 ^ 2 - 4 * k * R ^ 2 * ∑ v, hLogDiffLe v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.degree2 ^ 2) + (E.degree2 + (E.eval2 (intPairToRat p)).mean2) *
          (∑ v, (E.R v - (E.z v).mean2) * primeLogWeight (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).mean2) * ln v) := by
    intro ln hLogDiffLe pos h
    have := centered_norm_sq_weighted_lower E hp hR (ht p) (ln := fun v => primeLogWeight (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => hLogDiffLe v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hLogDiffLe : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hWitness h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hLogDiffLe
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have auxiliary_structure_of_components := (le_abs_self _).trans (abs_valuationPairing_le (IntegralEvaluation.u_ne_zero_of_adapted E hp v) (E.eval2 (intPairToRat p)) (E.z v))
    have err := combined_errors_le_evaluationError (C := C) le_rfl le_rfl (by linarith) k R E.H
    have ResidueVector : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) hLogTwoH
    linarith [mul_le_mul_of_nonneg_right (log_abs_u_le_height_add E hc hp v)
        (mul_nonneg (normOf_nonneg (E.z v).center2) (normOf_nonneg (E.eval2 (intPairToRat p)).center2)),
      mul_le_mul_of_nonneg_left (hProdLe v) hLogTwoH, mul_le_mul_of_nonneg_right ResidueVector X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [IntegralSupportData.u, hWitness]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IntegralEvaluation.u_ne_zero_of_adapted E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IntegralEvaluation.height_eq_log_abs_snd h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hLogDiffLe v
    have main := inf v₀ hWitness h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.laurentVolumeCorrection (E.eval2 (intPairToRat p)) (E.z v₀) (k * R) R = d.laurentVolumeCorrection _ _ E.degree2 (E.R v₀) by rw [degree2, hR]]
    linarith


theorem _root_.ArithmeticCore.E.DegreeConstants.local_evaluation_bounds {C : ℝ} (hC : 4 * 90 + 200 + 10 ≤ C) : d.LocalEvaluationBounds C :=
  ArithmeticCore.E.DegreeConstants.local_bounds_of_section_and_prime d (indicatorWeight := ArithmeticCore.E.DegreeConstants.adjusted_section_degree_bound d (le_refl (90 : ℝ))) (h₁ := by norm_num) (star := ArithmeticCore.E.DegreeConstants.disjoint_prime_evaluation_bound d (le_refl (200 : ℝ))) (h₂ := by norm_num) hC

end DegreeTheory
end AuxiliaryTheory
