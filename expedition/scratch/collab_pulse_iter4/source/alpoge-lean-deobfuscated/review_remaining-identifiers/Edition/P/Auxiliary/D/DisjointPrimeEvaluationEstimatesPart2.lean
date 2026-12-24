/- Reading edition
Combines adjusted section estimates with disjoint prime factor selections and logarithmic
error bounds to establish evaluation inequalities for sufficiently large constants.
-/

module
public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.R.RationalVolumeComparisonEstimates
import P.Auxiliary.I.IntegralEvaluationVolumeEstimates
import P.Auxiliary.P.PrimeValuationLogBounds
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) (C : ℝ)

def _root_.AuxiliaryTheory.primeLogWeight (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def DisjointPrimeEvaluationBound : Prop :=
  ∀ {k} (E : IntegralSupportData A k) (p : ℤ × ℤ) (ν : LocalPointData A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.IsAdapted (intPairToRat p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.adjustedDegree2 ν (E.sectionSubmodule (2 * E.degree2)) + ht p * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.degree2 ^ 2) +
        (E.degree2 + (E.eval2 (intPairToRat p)).mean2) * ∑ v, (E.R v - (E.z v).mean2) * primeLogWeight (𝔓 v) (E.u v p) -
        C * E.degree2 ^ 2 * Real.log (2 * E.degree2) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) - d.adjustedD ν (E.eval2 (intPairToRat p))) ∧
    ∀ v₀, E.mappedLift v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.adjustedDegree2 ν (E.sectionSubmodule (2 * E.degree2)) + ht p * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.degree2 ^ 2) +
        (E.degree2 + (E.eval2 (intPairToRat p)).mean2) * (∑ v, (E.R v - (E.z v).mean2) * primeLogWeight (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).mean2) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.degree2 ^ 2 * Real.log (2 * E.degree2) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) +
        d.laurentVolumeCorrection (E.eval2 (intPairToRat p)) (E.z v₀) E.degree2 (E.R v₀) (p.2 / p.1) - d.adjustedD ν (E.eval2 (intPairToRat p))

private theorem log_two_mul_nat_nonneg (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem eventually_disjoint_prime_bound : ∀ᶠ C in atTop, d.DisjointPrimeEvaluationBound C := by
  filter_upwards [eventually_ge_atTop 200] with C hC
  intro k E p ν 𝔓 hc hp hd hν
  have hm := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (sq_nonneg (E.degree2 : ℝ)) (log_two_mul_nat_nonneg E.degree2))
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := IntegralEvaluation.val_sum_le_log_card d E ν hc hp hd hν (fun _ => 0)
      fun j hj => IntegralEvaluation.eval_volume_le d E hc hp hj
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold primeLogWeight
    linarith
  · have h := IntegralEvaluation.val_sum_le_log_card d E ν hc hp hd hν _
      fun j hj => IntegralEvaluation.eval_volume_le_with_laurent d E hp hv₀ hlt hj
    rw [IntegralEvaluation.sum_restrictedVolume_sub_eq_correction d (IntegralEvaluation.supportFiltration_eval_boundedBy E hp)] at h
    unfold primeLogWeight
    linarith

section Branching
variable {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}

private theorem abs_entry_le_height (v : Fin k) (i j : Fin 2) : |E.mappedLift v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.mappedLift v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

private theorem totalRadius_zero_or_lower_bounds : E.degree2 = 0 ∨ (1 : ℝ) ≤ E.degree2 ∧ (1 : ℝ) ≤ E.H := by
  rcases Nat.eq_zero_or_pos E.degree2 with h | h
  · exact Or.inl h
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := E.R) h.ne'
  refine Or.inr ⟨by exact_mod_cast h, Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun hH => ?_)⟩
  have h0 : ∀ i j, E.mappedLift v i j = 0 := fun i j =>
    abs_nonpos_iff.mp (by have := abs_entry_le_height E v i j; omega)
  simpa [Matrix.det_fin_two, h0] using E.one v

private theorem abs_mul_add_mul_le {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg e]

private theorem log_abs_u_le_height_add (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  set N := max p.1.natAbs p.2.natAbs with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast IntegralEvaluation.one_le_max_abs_of_coprime hc
  have h1 : |p.1| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  have h2 : |p.2| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
  have hb : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * N := by
    exact_mod_cast abs_mul_add_mul_le (abs_entry_le_height E v 0 0) h1 (abs_entry_le_height E v 0 1) h2
  have hu : (1 : ℝ) ≤ |(E.u v p : ℝ)| := by
    exact_mod_cast Int.one_le_abs (IntegralEvaluation.u_ne_zero_of_adapted E hp v)
  have hH : (0 : ℝ) < 2 * E.H := by nlinarith
  calc Real.log |(E.u v p : ℝ)| ≤ Real.log (2 * E.H * N) := Real.log_le_log (by linarith) hb
    _ = ht p + Real.log (2 * E.H) := by
        rw [Real.log_mul hH.ne' (by positivity), ht, ← hN, add_comm]

private theorem pairwise_common_divisor_bound (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  set D := E.mappedLift v 0 0 * E.mappedLift w 0 1 - E.mappedLift v 0 1 * E.mappedLift w 0 0
  have hD : D ≠ 0 := fun h0 => E.pairwise_first_rows_independent hvw (by
    rw [E.cast v, E.cast w]
    simp only [intMatrixCast, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.mp h0)
  refine ⟨D, hD, ?_, fun m hWitness hw => IntegralEvaluation.dvd_det_of_dvd_linear_forms hc hWitness hw⟩
  have hb : |D| ≤ 2 * (E.H : ℤ) * E.H := by
    have := abs_mul_add_mul_le (abs_entry_le_height E v 0 0) (abs_entry_le_height E w 0 1)
      (by rw [abs_neg]; exact abs_entry_le_height E v 0 1) (abs_entry_le_height E w 0 0)
    rwa [neg_mul, ← sub_eq_add_neg] at this
  have hAbsDLeSq : |(D : ℝ)| ≤ (2 * E.H) ^ 2 := by
    have : |(D : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by exact_mod_cast hb
    nlinarith [sq_nonneg (E.H : ℝ)]
  calc Real.log |(D : ℝ)| ≤ Real.log ((2 * E.H) ^ 2) :=
        Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hD)) hAbsDLeSq
    _ = 2 * Real.log (2 * E.H) := by rw [Real.log_pow]; norm_num

end Branching

variable {d C} in
private theorem AdjustedSectionDegreeBound.neg_sum_le (h : d.AdjustedSectionDegreeBound C) {k : ℕ} (E : IntegralSupportData A k) (ν : LocalPointData A) :
    -∑ v, d.adjustedD ν (E.z v) - 4 * C * (E.degree2 ^ 2 * Real.log (2 * E.H) + E.degree2 ^ 2 * Real.log (2 * E.degree2)) ≤
      d.adjustedDegree2 ν (E.sectionSubmodule (2 * E.degree2)) := by
  refine le_trans (le_of_eq ?_) (h E ν (2 * E.degree2) le_rfl)
  rw [Finset.sum_neg_distrib]; push_cast
  rcases totalRadius_zero_or_lower_bounds E with h0 | ⟨hR, hH⟩
  · simp [h0]
  · rw [Real.log_mul (x := 2 * (E.H : ℝ)) (y := 2 * (E.degree2 : ℝ)) (by positivity) (by positivity)]
    ring

theorem eventually_evaluation_degree_bound : ∀ᶠ C in atTop, d.EvaluationDegreeBound C := by
  obtain ⟨C₁, hC₁, hg⟩ := ((eventually_ge_atTop 0).and d.eventually_adjusted_section_bound).exists
  obtain ⟨C₂, hC₂, hpe⟩ := ((eventually_ge_atTop 0).and d.eventually_disjoint_prime_bound).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC
  intro k E p hc hp
  have h₁ := hg.neg_sum_le E (LocalPointData.triv A)
  have h₂ := (hpe E p (LocalPointData.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) fun _ => Finset.disjoint_empty_left _).1
  simp only [primeLogWeight, Finset.sum_empty, mul_zero, Finset.sum_const_zero, d.adjustedD_triv,
    d.adjustedDegree_triv] at h₁ h₂
  have hn : 0 ≤ ht p * norm2 (E.eval2 (intPairToRat p)) ^ 2 :=
    mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)
  have hL : 4 * C₁ * (E.degree2 ^ 2 * Real.log (2 * E.H) + E.degree2 ^ 2 * Real.log (2 * E.degree2)) +
      C₂ * E.degree2 ^ 2 * Real.log (2 * E.degree2) ≤ C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by
    rcases totalRadius_zero_or_lower_bounds E with h0 | ⟨hR, hH⟩
    · simp [h0]
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.H : ℝ) ≤ 2 * E.H * E.degree2)
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.degree2 : ℝ) ≤ 2 * E.H * E.degree2)
    have := log_two_mul_nat_nonneg E.degree2
    calc _ ≤ 4 * C₁ * (E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) +
            E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) +
          C₂ * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by gcongr
      _ = (8 * C₁ + C₂) * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by ring
      _ ≤ _ := by gcongr; exact Real.log_nonneg (by nlinarith)
  nlinarith

private theorem exists_disjoint_eval_primes_with_log_bounds {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ primeLogWeight (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) y z ≤
        A.valuationPairingSum (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (norm2 z.center2 * norm2 y.center2) := by
  have hu := IntegralEvaluation.u_ne_zero_of_adapted E hp
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    IntegralEvaluation.exists_disjoint_prime_factor_split hu (mul_nonneg zero_le_two (log_two_mul_nat_nonneg E.H)) (pairwise_common_divisor_bound E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hP, hQ⟩ := h v
  have hs (ℓ : Nat.Primes) (hℓ : ((ℓ : ℕ) : ℤ) ∣ E.u v p) : ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    Finset.mem_union.2 ((hP ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (hP ℓ).2 (Or.inl hℓ), ?_, fun y z => ?_⟩
  · have := IntegralEvaluation.factor_log_sum_eq hs
    rw [Finset.sum_union hPQ] at this
    unfold primeLogWeight
    linarith
  · rw [ArithmeticModel.valuationPairing_eq_finite_sum (hu v) y z _ hs, Finset.sum_union hPQ]
    have : ∑ ℓ ∈ 𝔔 v, -A.localValuationPairing ℓ (E.u v p) y z ≤
        ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ * (norm2 z.center2 * norm2 y.center2) :=
      Finset.sum_le_sum fun ℓ _ => (neg_le_abs _).trans (IntegralEvaluation.abs_localValuationPairing_le ℓ _ y z)
    rw [← Finset.sum_mul, Finset.sum_neg_distrib] at this
    nlinarith [mul_le_mul_of_nonneg_right hQ
      (mul_nonneg dist_nonneg dist_nonneg : 0 ≤ norm2 z.center2 * norm2 y.center2)]

private theorem weighted_sum_lower_bound_of_log_bounds {k R : ℕ} (t : ℝ) (mv : Fin k → ℝ) (hFiberEstimate4 : ∀ v, |mv v| ≤ R) (m : ℝ) (hm : m = ∑ v, mv v)
    (hm' : |m| ≤ (k : ℝ) * R) (ln δ : Fin k → ℝ) (hδ : ∀ v, 0 ≤ δ v) (hln : ∀ v, t - δ v ≤ ln v) :
    t * (((k : ℝ) * R) ^ 2 - m ^ 2) - 4 * k * R ^ 2 * ∑ v, δ v ≤
      ((k : ℝ) * R + m) * ∑ v, ((R : ℝ) - mv v) * ln v := by
  have hsum : t * ((k : ℝ) * R - m) - 2 * R * ∑ v, δ v ≤
      ∑ v, ((R : ℝ) - mv v) * ln v := by
    calc _ = ∑ v, (((R : ℝ) - mv v) * t - 2 * R * δ v) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hm]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
          obtain ⟨h1, h2⟩ := abs_le.1 (hFiberEstimate4 v)
          nlinarith [mul_le_mul_of_nonneg_left (hln v) (by linarith : (0 : ℝ) ≤ R - mv v),
            mul_le_mul_of_nonneg_right (by linarith : (R : ℝ) - mv v ≤ 2 * R) (hδ v)]
  obtain ⟨h1, h2⟩ := abs_le.1 hm'
  have hRadiusErrorNonneg : 0 ≤ 2 * (R : ℝ) * ∑ v, δ v :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hδ v)
  nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ k * R + m),
    mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) * R + m ≤ 2 * (k * R)) hRadiusErrorNonneg]

private theorem errorBound_le {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * (((k : ℝ) * R) ^ 2 * Real.log (2 * H) + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
        C₂ * ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) + 10 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) ≤
      evaluationError C k R H ∧ Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤ evaluationError C k R H := by
  have hL := log_two_mul_nat_nonneg H
  have hM : 0 ≤ Real.log (2 * ((k : ℝ) * R)) := by exact_mod_cast log_two_mul_nat_nonneg (k * R)
  have hk : (k : ℝ) ≤ k ^ 3 ∧ (k : ℝ) ^ 2 ≤ k ^ 3 := by
    norm_cast
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    exact ⟨Nat.le_self_pow (by norm_num) k, Nat.pow_le_pow_right hk (by norm_num)⟩
  have b : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := mul_nonneg (by positivity) hL
  have c : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := mul_nonneg (sq_nonneg _) hM
  have a : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk.2 (sq_nonneg _)) hL
  have a' : Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤
      (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    nlinarith [mul_le_mul_of_nonneg_right hk.1 (mul_nonneg (sq_nonneg (R : ℝ)) hL)]
  unfold evaluationError
  rw [show (2 : ℝ) * k * R = 2 * (k * R) by ring]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hC b, mul_le_mul_of_nonneg_right hC c,
    mul_le_mul_of_nonneg_left a h₁, mul_nonneg h₂ b]

theorem eventually_local_evaluation_bounds : ∀ᶠ C in atTop, d.LocalEvaluationBounds C := by
  obtain ⟨C₁, hG, hC₁⟩ := (d.eventually_adjusted_section_bound.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, hC2Prop, hC₂⟩ := (d.eventually_disjoint_prime_bound.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC
  intro k E R p ν hR hc hp hν
  have hTotalRadiusEq : E.degree2 = k * R := by simp [LocalModels.Data2.degree2, hR]
  have hF := IntegralEvaluation.supportFiltration_eval_boundedBy E hp
  rw [hTotalRadiusEq] at hF
  have hCenteredNormLeR (v) : norm2 (E.z v).center2 ≤ R := by simpa [hR v] using IntegralEvaluation.norm_truncation_le (E.int v)
  have hAbsFirstMomentLeR (v) : |(E.z v).mean2| ≤ R := by simpa [hR v] using IntegralEvaluation.abs_degree_le (E.int v)
  have hFn : norm2 (E.eval2 (intPairToRat p)).center2 ≤ (k : ℝ) * R := by exact_mod_cast IntegralEvaluation.norm_truncation_le hF
  have hFiberAbsFirstMomentLe : |(E.eval2 (intPairToRat p)).mean2| ≤ (k : ℝ) * R := by exact_mod_cast IntegralEvaluation.abs_degree_le hF
  have hL := log_two_mul_nat_nonneg E.H
  have hCenteredNormProductLe (v) : norm2 (E.z v).center2 * norm2 (E.eval2 (intPairToRat p)).center2 ≤ R * (k * R) :=
    mul_le_mul (hCenteredNormLeR v) hFn dist_nonneg (by positivity)
  have hFiberMassAux := Filtration2.normOf_truncation_sq (by exact A.mass) (E.eval2 (intPairToRat p))
  obtain ⟨𝔓, hd, hPrimeSetSpec⟩ := exists_disjoint_eval_primes_with_log_bounds E hc hp
  have hDisjointSupp (v) : Disjoint (𝔓 v) ν.supp :=
    Finset.disjoint_left.2 fun {ℓ} hℓ hs => hν ℓ hs v ((hPrimeSetSpec v).1 ℓ hℓ)
  have hg : ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) ≤
      ∑ v, A.valuationPairingSum (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) +
        2 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * E.H) := by
    calc _ ≤ ∑ v, (A.valuationPairingSum (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) +
            k * (2 * Real.log (2 * E.H)) * (R * (k * R))) :=
          Finset.sum_le_sum fun v _ => ((hPrimeSetSpec v).2.2 _ _).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCenteredNormProductLe v)
              (mul_nonneg k.cast_nonneg (mul_nonneg zero_le_two hL))))
      _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
  obtain ⟨hDetermination, quadratic_form_affine_degree_two⟩ := hC2Prop E p ν 𝔓 hc hp hd hDisjointSupp
  have hGEvaluation := hG.neg_sum_le E ν
  have hCombinedErrorsLe := errorBound_le hC₁ hC₂ hC k R E.H
  rw [hTotalRadiusEq] at hDetermination quadratic_form_affine_degree_two hGEvaluation
  push_cast at hDetermination quadratic_form_affine_degree_two hGEvaluation
  simp only [hR] at hDetermination quadratic_form_affine_degree_two
  have hIntegralEvaluation := IntegralEvaluation.supportFiltration_degree_eq_sum E hp
  have hHeightGapNonneg (v) : 0 ≤ max (ht p - Real.log |(E.u v p : ℝ)|) 0 := le_max_right _ _
  refine ⟨?_, fun v => ?_, fun v₀ hg1 hlt => ?_⟩
  · have hmid := weighted_sum_lower_bound_of_log_bounds (ht p) _ hAbsFirstMomentLeR _ hIntegralEvaluation hFiberAbsFirstMomentLe (fun v => primeLogWeight (𝔓 v) (E.u v p))
      (fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (hPrimeSetSpec v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith
    rw [Finset.sum_add_distrib] at hmid
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmid
    linear_combination hDetermination + hmid + hGEvaluation + hg + hCombinedErrorsLe.1 + ht p * hFiberMassAux
  · have h0 : 0 ≤ norm2 (E.z v).center2 * norm2 (E.eval2 (intPairToRat p)).center2 := mul_nonneg dist_nonneg dist_nonneg
    linear_combination (le_abs_self _).trans
        (ArithmeticModel.abs_valuationPairing_le (IntegralEvaluation.u_ne_zero_of_adapted E hp v) (E.eval2 (intPairToRat p)) (E.z v)) +
      mul_le_mul_of_nonneg_right (log_abs_u_le_height_add E hc hp v) h0 +
      mul_le_mul_of_nonneg_left (hCenteredNormProductLe v) hL + hCombinedErrorsLe.2
  · have hu0 : E.u v₀ p = p.1 := by simp [IntegralSupportData.u, hg1]
    have hp1 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hu0 ▸ IntegralEvaluation.u_ne_zero_of_adapted E hp v₀
    have hp2 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast (by rintro h0; simp [h0] at hlt : p.2 ≠ 0)
    have hq : Real.log |(p.2 : ℝ) / p.1| = ht p - Real.log |(p.1 : ℝ)| := by
      rw [IntegralEvaluation.height_eq_log_abs_snd hlt, abs_div, Real.log_div (abs_ne_zero.2 hp2) (abs_ne_zero.2 hp1)]
    have hmid := weighted_sum_lower_bound_of_log_bounds (ht p) _ hAbsFirstMomentLeR _ hIntegralEvaluation hFiberAbsFirstMomentLe
      (fun v => primeLogWeight (𝔓 v) (E.u v p) + if v = v₀ then Real.log |(p.2 : ℝ) / p.1| else 0)
      (fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (hPrimeSetSpec v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        rcases eq_or_ne v v₀ with rfl | hWitness
        · simp only [hu0, ne_eq, not_true_eq_false, ↓reduceIte] at *
          linarith
        · simp only [hWitness, ne_eq, not_false_eq_true, ↓reduceIte]
          linarith
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter] at hmid
    linear_combination quadratic_form_affine_degree_two v₀ hg1 hlt + hmid + hGEvaluation + hg + hCombinedErrorsLe.1 + ht p * hFiberMassAux

end DegreeTheory
end AuxiliaryTheory
