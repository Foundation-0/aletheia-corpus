import Mathlib
import ZilberPink.ModularCurves.Analysis.DominationMonotonicity
import ZilberPink.ModularCurves.Analysis.TaylorEstimates
import ZilberPink.ModularCurves.Analysis.SpanDomination
import ZilberPink.ModularCurves.Analysis.PeriodicIndependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.PeriodicPolynomialIndependence

open Complex Metric

theorem span_consts {N : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ (K : ℕ) (K0 : ℝ), 1 ≤ K0 ∧ ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, ZilberPinkModularCurves.aC l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖ZilberPinkModularCurves.aC l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), ZilberPinkModularCurves.aC k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1) := by
  obtain ⟨μ0, κ0, hA⟩ := ZilberPinkModularCurves.A.taylorDominationCompact_holds N g (ball 0 1) {0} (1 / 2) isOpen_ball
    (isConnected_ball one_pos) hg isCompact_singleton (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_subset_ball (by norm_num))
  refine ⟨μ0, max κ0 1, le_max_right _ _, fun c => ⟨?_, ?_⟩⟩
  · intro h0 q hq
    by_contra hne
    obtain ⟨-, -, l, hl, hal, -⟩ := hA c ⟨q, hq, hne⟩ 0 rfl
    exact hal (h0 l hl)
  · intro M hM hcoef q hq
    set φ : ℂ → ℂ := fun q => ∑ j, c j * g j q with hφ
    have hdiff : DifferentiableOn ℂ φ (ball 0 1) := ZilberPinkModularCurves.A.SpanTaylorDomination.diff_comb g _ hg c
    have hK1 : 0 ≤ max κ0 1 := le_trans zero_le_one (le_max_right _ _)
    have hbd : ∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖φ t‖ ≤ max κ0 1 * M := by
      intro t ht
      have htb : t ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ht
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, φ u ≠ 0
      · obtain ⟨-, -, l, hl, -, hsup⟩ := hA c hz 0 rfl
        have h1 : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
        calc ‖φ t‖ ≤ κ0 * ‖ZilberPinkModularCurves.aC l φ 0‖ * (1 / 2) ^ l := hsup t ht
          _ ≤ max κ0 1 * M * 1 :=
            mul_le_mul (mul_le_mul (le_max_left _ _) (hcoef l hl) (norm_nonneg _) hK1) h1 h2
              (mul_nonneg hK1 hM)
          _ = max κ0 1 * M := mul_one _
      · push_neg at hz
        rw [hz t htb, norm_zero]
        exact mul_nonneg hK1 hM
    have hdc : DiffContOnCl ℂ φ (ball 0 (1 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hdiff.mono (closedBall_subset_ball (by norm_num))
    have h := ZilberPinkModularCurves.A.A0b_holds φ 0 (1 / 2) (max κ0 1 * M) (by norm_num) hdc hbd (μ0 + 1) q
      (by rw [sub_zero]; linarith)
    have e : ‖q - 0‖ / (1 / 2 : ℝ) = 2 * ‖q‖ := by rw [sub_zero]; ring
    simp only [sub_zero] at h
    rw [← e, sub_zero]
    exact h

end ZilberPinkModularCurves.A.PeriodicPolynomialIndependence

namespace ZilberPinkModularCurves.A

open Complex Metric ZilberPinkModularCurves.A.PeriodicPolynomialIndependence

theorem spanOrderEstimate_holds : ZilberPinkModularCurves.A.A7T := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := span_consts g hg
  refine ⟨K, (δ + 1) * (2 * K0 * 2 ^ (K + 1)), by positivity, fun w => ⟨?_, ?_⟩⟩
  · intro u hu
    set M := ‖taylorCoeffTupleAtZero K g w‖ with hM
    have hhead : head K g w u = ∑ i : Fin (δ + 1),
        u ^ (i : ℕ) * ∑ k ∈ Finset.range (K + 1), aC k (spanCoefficientFun g w i) 0 * ee u ^ k := by
      simp only [head, TruncatedExpPolynomial, taylorCoeffTupleAtZero, qParamOne_nat_mul_eq_pow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => aC k (spanCoefficientFun g w i) 0 * ee u ^ k), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hrepr : polynomialPeriodicSum g w u - head K g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) *
        (spanCoefficientFun g w i (ee u) - ∑ k ∈ Finset.range (K + 1), aC k (spanCoefficientFun g w i) 0 * ee u ^ k) := by
      rw [sfun_eq_sum_pow_mul_phiA, hhead, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hi : ∀ i : Fin (δ + 1), ‖u ^ (i : ℕ) *
        (spanCoefficientFun g w i (ee u) - ∑ k ∈ Finset.range (K + 1), aC k (spanCoefficientFun g w i) 0 * ee u ^ k)‖ ≤
        2 * K0 * 2 ^ (K + 1) * M * ‖ee u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
      intro i
      have hc : ∀ l ≤ K, ‖aC l (fun q => ∑ j, w i j * g j q) 0‖ ≤ M := by
        intro l hl
        have h1 : ‖taylorCoeffTupleAtZero K g w ⟨l, by omega⟩ i‖ ≤ ‖taylorCoeffTupleAtZero K g w ⟨l, by omega⟩‖ := norm_le_pi_norm _ i
        have h2 : ‖taylorCoeffTupleAtZero K g w ⟨l, by omega⟩‖ ≤ M := norm_le_pi_norm _ _
        exact le_trans h1 h2
      have hr := (hS (w i)).2 M (norm_nonneg _) hc (ee u) hu
      have hu1 : ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ δ := by
        calc ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ (i : ℕ) := by gcongr; linarith
          _ ≤ (1 + ‖u‖) ^ δ := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
      rw [norm_mul, norm_pow]
      calc ‖u‖ ^ (i : ℕ) * ‖spanCoefficientFun g w i (ee u) -
            ∑ k ∈ Finset.range (K + 1), aC k (spanCoefficientFun g w i) 0 * ee u ^ k‖
          ≤ (1 + ‖u‖) ^ δ * (2 * (K0 * M) * (2 * ‖ee u‖) ^ (K + 1)) :=
            mul_le_mul hu1 hr (norm_nonneg _) (by positivity)
        _ = 2 * K0 * 2 ^ (K + 1) * M * ‖ee u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by ring
    rw [hrepr]
    calc ‖∑ i : Fin (δ + 1), u ^ (i : ℕ) *
          (spanCoefficientFun g w i (ee u) - ∑ k ∈ Finset.range (K + 1), aC k (spanCoefficientFun g w i) 0 * ee u ^ k)‖
        ≤ ∑ i : Fin (δ + 1), 2 * K0 * 2 ^ (K + 1) * M * ‖ee u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => hi i))
      _ = (δ + 1) * (2 * K0 * 2 ^ (K + 1)) * M * ‖ee u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · rintro ⟨u, hu, hfu⟩ he
    apply hfu
    rw [sfun_eq_sum_pow_mul_phiA]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h0 : ∀ l ≤ K, aC l (fun q => ∑ j, w i j * g j q) 0 = 0 := by
      intro l hl
      exact congrFun (congrFun he ⟨l, by omega⟩) i
    have := (hS (w i)).1 h0 (ee u) (expTwoPiI_mem_ball hu)
    simp only [spanCoefficientFun]
    rw [this, mul_zero]

end ZilberPinkModularCurves.A
