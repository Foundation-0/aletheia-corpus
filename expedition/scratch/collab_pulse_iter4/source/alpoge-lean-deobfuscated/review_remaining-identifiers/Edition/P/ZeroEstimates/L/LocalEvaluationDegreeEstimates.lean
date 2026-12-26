/- Reading edition
Uses elementary cubic and logarithmic inequalities together with prime sets disjoint from
the local support to establish local evaluation bounds for C ≥ 920.
-/

module

public import P.ZeroEstimates.E.EvaluationErrorAbsorbsLogarithmicTerms

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem nat_cast_le_cube (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ k)
    nlinarith

theorem log_two_mul_nonneg (a b : ℕ) : 0 ≤ Real.log (2 * ((a : ℝ) * b)) := by
  have h : (2 * ((a : ℝ) * b)) = ((2 * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem log_two_mul_height_product_nonneg (H a b : ℕ) : 0 ≤ Real.log (2 * (H : ℝ) * ((a : ℝ) * b)) := by
  have h : (2 * (H : ℝ) * ((a : ℝ) * b)) = ((2 * H * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem localEvaluationBounds_of_le {C : ℝ} (hC : 920 ≤ C) : d.LocalEvaluationBounds C := by
  intro k E R p ν hR hc hp hν
  obtain ⟨𝔓, hd, hPartitionAux⟩ := exists_disjoint_prime_divisor_sets E hc hp
  have hdisj : ∀ v, Disjoint (𝔓 v) ν.supp := fun v =>
    Finset.disjoint_left.mpr fun ℓ h1 h2 => hν ℓ h2 v ((hPartitionAux v).1 ℓ h1)
  have hL : 0 ≤ Real.log (2 * (E.H : ℝ)) := log_two_mul_nat_nonneg2 E.H
  have hTotalRadius2 : E.degree2 = k * R := totalRadius_eq_mul_of_constant E hR
  have hSizeEqKR : (E.degree2 : ℝ) = k * R := by exact_mod_cast hTotalRadius2
  have hpe := disjointPrimeEvaluationBound_of_ge d (le_refl 200) E p ν 𝔓 hc hp hd hdisj
  have hg := product_section_adjusted_degree_ge d E ν
  rw [Finset.sum_neg_distrib] at hg
  have hfc : norm2 (E.eval2 (intPairToRat p)).center2 ≤ E.degree2 := IntegralEvaluation.norm_truncation_le (IntegralEvaluation.supportFiltration_eval_boundedBy E hp)
  have hCenteredNormLeR : ∀ v, norm2 (E.z v).center2 ≤ R := fun v => by
    have := IntegralEvaluation.norm_truncation_le (E.int v); rwa [hR v] at this
  have hnn : ∀ v, norm2 (E.z v).center2 * norm2 (E.eval2 (intPairToRat p)).center2 ≤ R * (k * R) := fun v => by
    rw [← hSizeEqKR]; exact mul_le_mul (hCenteredNormLeR v) hfc dist_nonneg (Nat.cast_nonneg _)
  have hSumLe : ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) ≤
      ∑ v, A.valuationPairingSum (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) +
        k * (k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := by
    have : ∀ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) ≤
        A.valuationPairingSum (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) + k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R)) := by
      intro v
      have h1 := (hPartitionAux v).2.2 (E.eval2 (intPairToRat p)) (E.z v)
      have h3 : 0 ≤ (k : ℝ) * (2 * Real.log (2 * (E.H : ℝ))) := by positivity
      have := mul_le_mul_of_nonneg_left (hnn v) h3
      linarith
    calc _ ≤ ∑ v, (A.valuationPairingSum (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) +
          k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := Finset.sum_le_sum fun v _ => this v
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := evaluation_error_bound_of_le hC k R E.H (fun h => by rw [← hTotalRadius2] at h; exact SupportReduction.one_le_height_of_totalRadius_pos E h)
  have hKRSqMulNonneg := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_two_mul_nonneg k R)
  have hKRSqMulHNonneg := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_two_mul_height_product_nonneg E.H k R)
  rw [hSizeEqKR] at hpe hg
  refine ⟨?_, fun v => ?_, fun v₀ hv₀ hlt => ?_⟩
  · have mid := weighted_height_lower_bound E hp hR (ht p) (ln := fun v => primeLogWeight (𝔓 v) (E.u v p))
      (δ := fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (le_max_right _ _) (by positivity))
      (fun v => by
        have h1 := (hPartitionAux v).2.1
        have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith)
    beta_reduce at mid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hSizeEqKR] at mid
    linarith [hpe.1]
  · have hu := IntegralEvaluation.u_ne_zero_of_adapted E hp v
    have h1 := ArithmeticModel.abs_valuationPairing_le hu (E.eval2 (intPairToRat p)) (E.z v)
    have h2 := log_abs_eval_le_height_add E hc hp v
    have hCenteredNormProdNonneg : 0 ≤ norm2 (E.z v).center2 * norm2 (E.eval2 (intPairToRat p)).center2 := mul_nonneg dist_nonneg dist_nonneg
    have h3 := mul_le_mul_of_nonneg_right h2 hCenteredNormProdNonneg
    have h5 := mul_le_mul_of_nonneg_left (hnn v) hL
    have hKMulLeCubeMul : (k : ℝ) * (R ^ 2 * Real.log (2 * (E.H : ℝ))) ≤ (k : ℝ) ^ 3 * (R ^ 2 * Real.log (2 * (E.H : ℝ))) :=
      mul_le_mul_of_nonneg_right (nat_cast_le_cube k) (by positivity)
    have h7 := le_abs_self (A.valuationPairingSum (E.u v p) (E.eval2 (intPairToRat p)) (E.z v))
    have hCubeSqLogNonneg : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * (E.H : ℝ)) := by positivity
    nlinarith
  · have hu0 : E.u v₀ p = p.1 := by simp [IntegralSupportData.u, hv₀]
    have hp1 : p.1 ≠ 0 := hu0 ▸ IntegralEvaluation.u_ne_zero_of_adapted E hp v₀
    have hp2 : p.2 ≠ 0 := by
      intro h; rw [h] at hlt; simp at hlt
    have hHtEqLogAbsSnd : ht p = Real.log |(p.2 : ℝ)| := IntegralEvaluation.height_eq_log_abs_snd hlt
    have hLogAbsDiv : Real.log |((p.2 / p.1 : ℚ) : ℝ)| = Real.log |(p.2 : ℝ)| - Real.log |(p.1 : ℝ)| := by
      push_cast
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (by exact_mod_cast hp2)) (abs_ne_zero.mpr (by exact_mod_cast hp1))]
    have mid := weighted_height_lower_bound E hp hR (ht  p)
      (ln := fun v => primeLogWeight (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (δ := fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (by split_ifs <;> simp) (by positivity))
      (fun v => by
        have h1 := (hPartitionAux v).2.1
        by_cases hWitness : v = v₀
        · subst hWitness
          simp only [ne_eq, eq_self_iff_true, not_true_eq_false, ite_true, ite_false]
          have hLogAbsUEqFst : Real.log |(E.u v p : ℝ)| = Real.log |(p.1 : ℝ)| := by rw [hu0]
          linarith
        · have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
          simp only [ne_eq, hWitness, not_false_eq_true, if_true, if_false]
          linarith)
    beta_reduce at mid
    have hsum : ∑ v, ((E.R v : ℝ) - (E.z v).mean2) *
        (primeLogWeight (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0) =
        ∑ v, ((E.R v : ℝ) - (E.z v).mean2) * primeLogWeight (𝔓 v) (E.u v p) +
          ((E.R v₀ : ℝ) - (E.z v₀).mean2) * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hSizeEqKR] at mid
    have hLaurent := hpe.2 v₀ hv₀ hlt
    have hb : d.laurentVolumeCorrection (E.eval2 (intPairToRat p)) (E.z v₀) E.degree2 (E.R v₀) (p.2 / p.1) =
        d.laurentVolumeCorrection (E.eval2 (intPairToRat p)) (E.z v₀) (k * R) R (p.2 / p.1) := by rw [hTotalRadius2, hR v₀]
    rw [hb] at hLaurent
    rw [Finset.sum_filter]
    linarith

end ZeroEstimates.BoxEstimates
