import Mathlib
import ZilberPink.ModularCurves.Analysis.ShiftedLeadingTerms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.PeriodicPolynomialIndependence

open Complex Metric

theorem small_case {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (K : ℕ) (K0 : ℝ) (hK0 : 1 ≤ K0)
    (hS : ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, aC l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖aC l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), aC k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1))
    (μ1 : ℕ) (κ1 : ℝ)
    (hB : ∀ v : Fin ((δ + 1) * (K + 1)) → ℂ, ∀ ζ ∈ ({0} : Set ℂ),
      (v ≠ 0 → TaylorDomination μ1 κ1 (1 / 4) (fun u => ∑ j, v j * bf δ K j u) ζ) ∧
        ∃ l ≤ μ1, ‖v‖ ≤ κ1 * ‖aC l (fun u => ∑ j, v j * bf δ K j u) ζ‖)
    (w : Fin (δ + 1) → Fin N → ℂ) (hw : ∃ u ∈ UpperHalfPlaneSet₅, polynomialPeriodicSum g w u ≠ 0)
    (ζ : ℂ) (hζ : 3 / 4 ≤ ζ.im)
    (hq1 : Real.exp 2 * ‖ee ζ‖ ≤ 1 / 4)
    (hq2 : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖ee ζ‖ * |κ1| * 4 ^ μ1 ≤ 1 / 2) :
    TaylorDomination μ1 (2 * κ1 + 1) (1 / 4) (polynomialPeriodicSum g w) ζ := by
  obtain ⟨w', hw'⟩ := shift_repr g w ζ
  set q0 := ee ζ with hq0
  set Q := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with hC1
  have hq0ne : q0 ≠ 0 := Complex.exp_ne_zero _
  have hqZeroPos : 0 < ‖q0‖ := norm_pos_iff.2 hq0ne
  have hQ1 : 1 ≤ Q := Real.one_le_exp (by norm_num)
  have hq0le1 : ‖q0‖ ≤ 1 := by nlinarith
  have hK0' : 0 ≤ K0 := by linarith
  have hC1n : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two hK0')
    (by positivity))
  set x' : Fin ((δ + 1) * (K + 1)) → ℂ := fun i =>
    aC ((finProdFinEquiv.symm i).2 : ℕ) (spanCoefficientFun g w' (finProdFinEquiv.symm i).1) 0 with hx'
  set x : Fin ((δ + 1) * (K + 1)) → ℂ := fun i => x' i * q0 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    with hx
  set H : ℂ → ℂ := fun v => polynomialPeriodicSum g w (ζ + v) with hH
  set E : ℂ → ℂ := fun v => ∑ i, x i * bf δ K i v with hE
  set M := ‖x'‖ with hM
  have hMx : M * ‖q0‖ ^ K ≤ ‖x‖ := by
    have hp : 0 < ‖q0‖ ^ K := pow_pos hqZeroPos K
    have h : M ≤ ‖x‖ / ‖q0‖ ^ K := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hp.le)).2 (fun i => ?_)
      rw [le_div_iff₀ hp]
      calc ‖x' i‖ * ‖q0‖ ^ K ≤ ‖x' i‖ * ‖q0‖ ^ ((finProdFinEquiv.symm i).2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hq0le1
              (Fin.is_le _)) (norm_nonneg _)
        _ = ‖x i‖ := by simp only [x, norm_mul, norm_pow]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    rwa [le_div_iff₀ hp] at h
  have hcoef : ∀ j : Fin (δ + 1), ∀ l ≤ K, ‖aC l (fun q => ∑ k, w' j k * g k q) 0‖ ≤ M := by
    intro j l hl
    have h := norm_le_pi_norm x' (finProdFinEquiv (j, ⟨l, by omega⟩))
    simp only [x', Equiv.symm_apply_apply] at h
    exact h
  have hxne : x ≠ 0 := by
    intro hx0
    obtain ⟨u, hu, hfu⟩ := hw
    apply hfu
    have hphi : ∀ j, ∀ q ∈ ball (0 : ℂ) 1, ∑ k, w' j k * g k q = 0 := by
      intro j
      refine (hS (w' j)).1 (fun l hl => ?_)
      have h := congrFun hx0 (finProdFinEquiv (j, ⟨l, by omega⟩))
      simp only [x, x', Pi.zero_apply, Equiv.symm_apply_apply] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ hq0ne)
    have hu2 : ζ + (u - ζ) = u := by ring
    have h := hw' (u - ζ)
    rw [hu2] at h
    rw [h]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hmem : q0 * ee (u - ζ) ∈ ball (0 : ℂ) 1 := by
      rw [hq0, ← expTwoPiI_add₅, hu2]
      exact expTwoPiI_mem_ball hu
    simp only [spanCoefficientFun]
    rw [hphi j _ hmem, mul_zero]
  obtain ⟨hBtd, l2, hl2, hxb⟩ := hB x 0 rfl
  obtain ⟨hκ1, -, l1, hl1, -, hEsup⟩ := hBtd hxne
  have hHd : DifferentiableOn ℂ H (ball 0 (1 / 2)) :=
    (differentiableOn_sfun_upperHalfPlane g hg w).comp (s := ball 0 (1 / 2)) (f := fun v => ζ + v) (by fun_prop)
      (fun v hv => shift_mem_Hc hζ hv)
  have hEd : Differentiable ℂ E := by
    simp only [E, bf, ee]
    fun_prop
  have hT : ∀ t ∈ closedBall (0 : ℂ) (1 / 4), ‖H t - E t‖ ≤ C1 * ‖q0‖ * ‖x‖ := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 / 4 := by simpa using ht
    have hee : ‖ee t‖ ≤ Q := by
      rw [ZilberPinkModularCurves.norm_expTwoPiI₄]
      apply Real.exp_le_exp.2
      have h1 := abs_le.1 (Complex.abs_im_le_norm t)
      have hpi := Real.pi_pos
      have hpi4 := Real.pi_le_four
      nlinarith
    have hq : ‖q0 * ee t‖ ≤ Q * ‖q0‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg q0, norm_nonneg (ee t)]
    have hq4 : ‖q0 * ee t‖ ≤ 1 / 4 := by linarith
    have hEt : E t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
        aC k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * ee t) ^ k := by
      simp only [E, sum_mul_bf_eq_double_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => aC k (fun q => ∑ k', w' j k' * g k' q) 0 *
        (q0 * ee t) ^ k) (K + 1)]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [x, x', Equiv.symm_apply_apply, mul_pow]
      rw [show spanCoefficientFun g w' j = fun q => ∑ k', w' j k' * g k' q from rfl]
      ring
    have hHt : H t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * ee t) := by
      simp only [H]
      rw [hw' t]
      rfl
    rw [hHt, hEt, ← Finset.sum_sub_distrib]
    have hj : ∀ j : Fin (δ + 1), ‖t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * ee t) -
        t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
          aC k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * ee t) ^ k‖ ≤
        2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
      intro j
      rw [← mul_sub, norm_mul, norm_pow]
      have h1 : ‖t‖ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have hr := (hS (w' j)).2 M (norm_nonneg _) (hcoef j) (q0 * ee t) hq4
      have hKM : 0 ≤ 2 * (K0 * M) := mul_nonneg zero_le_two (mul_nonneg hK0' (norm_nonneg _))
      calc ‖t‖ ^ (j : ℕ) * ‖∑ k', w' j k' * g k' (q0 * ee t) - ∑ k ∈ Finset.range (K + 1),
            aC k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * ee t) ^ k‖
          ≤ 1 * (2 * (K0 * M) * (2 * ‖q0 * ee t‖) ^ (K + 1)) :=
            mul_le_mul h1 hr (norm_nonneg _) zero_le_one
        _ ≤ 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) _) hKM
    calc _ ≤ ∑ j : Fin (δ + 1), 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => hj j))
      _ = C1 * ‖q0‖ * (M * ‖q0‖ ^ K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC1]
          push_cast
          ring
      _ ≤ C1 * ‖q0‖ * ‖x‖ := mul_le_mul_of_nonneg_left hMx (mul_nonneg hC1n (norm_nonneg _))
  have hTd : DifferentiableOn ℂ (fun v => H v - E v) (ball 0 (1 / 2)) :=
    hHd.sub hEd.differentiableOn
  have hsplit : ∀ l, aC l H 0 = aC l E 0 + aC l (fun v => H v - E v) 0 := by
    intro l
    calc aC l H 0 = aC l (fun v => E v + (H v - E v)) 0 := by
          congr 1
          funext v
          ring
      _ = _ := aC_add_of isOpen_ball (mem_ball_self (by norm_num)) hEd.differentiableOn hTd l
  set τ := C1 * ‖q0‖ * ‖x‖ with hτ
  have hTc : ∀ l, ‖aC l (fun v => H v - E v) 0‖ * (1 / 4) ^ l ≤ τ := by
    intro l
    refine ZilberPinkModularCurves.A.cauchyEstimate_holds _ 0 (1 / 4) _ (by norm_num) ?_ hT l
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact hTd.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨ls, hls, hmax⟩ := Finset.exists_max_image (Finset.range (μ1 + 1))
    (fun l => ‖aC l H 0‖ * (1 / 4 : ℝ) ^ l) ⟨0, by simp⟩
  set m := ‖aC ls H 0‖ * (1 / 4 : ℝ) ^ ls with hm
  have hEl : ∀ l ≤ μ1, ‖aC l E 0‖ * (1 / 4 : ℝ) ^ l ≤ m + τ := by
    intro l hl
    have h1 : aC l E 0 = aC l H 0 - aC l (fun v => H v - E v) 0 := by
      rw [hsplit l]
      ring
    rw [h1]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ l := by positivity
    calc ‖aC l H 0 - aC l (fun v => H v - E v) 0‖ * (1 / 4) ^ l
        ≤ (‖aC l H 0‖ + ‖aC l (fun v => H v - E v) 0‖) * (1 / 4) ^ l :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp
      _ = ‖aC l H 0‖ * (1 / 4) ^ l + ‖aC l (fun v => H v - E v) 0‖ * (1 / 4) ^ l := by ring
      _ ≤ m + τ := add_le_add (hmax l (Finset.mem_range.2 (by omega))) (hTc l)
  have hmt : 0 ≤ m + τ := le_trans (by positivity) (hEl 0 (Nat.zero_le _))
  have hx2 : ‖x‖ ≤ κ1 * 4 ^ μ1 * (m + τ) := by
    have h4 : ‖aC l2 E 0‖ ≤ (m + τ) * 4 ^ μ1 := by
      have ha := hEl l2 hl2
      have hpow : (4 : ℝ) ^ l2 ≤ 4 ^ μ1 := pow_le_pow_right₀ (by norm_num) hl2
      calc ‖aC l2 E 0‖ = ‖aC l2 E 0‖ * (1 / 4 : ℝ) ^ l2 * 4 ^ l2 := by
            rw [mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (m + τ) * 4 ^ l2 := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ (m + τ) * 4 ^ μ1 := mul_le_mul_of_nonneg_left hpow hmt
    calc ‖x‖ ≤ κ1 * ‖aC l2 E 0‖ := hxb
      _ ≤ κ1 * ((m + τ) * 4 ^ μ1) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = κ1 * 4 ^ μ1 * (m + τ) := by ring
  have hτm : τ ≤ m := by
    have h1 : τ ≤ C1 * ‖q0‖ * (κ1 * 4 ^ μ1 * (m + τ)) :=
      mul_le_mul_of_nonneg_left hx2 (mul_nonneg hC1n (norm_nonneg _))
    rw [abs_of_pos (by linarith : (0 : ℝ) < κ1)] at hq2
    have h3 : (C1 * ‖q0‖ * κ1 * 4 ^ μ1) * (m + τ) ≤ 1 / 2 * (m + τ) :=
      mul_le_mul_of_nonneg_right hq2 hmt
    have h2 : C1 * ‖q0‖ * (κ1 * 4 ^ μ1 * (m + τ)) = (C1 * ‖q0‖ * κ1 * 4 ^ μ1) * (m + τ) := by ring
    linarith
  have hmpos : 0 < m := by
    by_contra hle
    have hle' : m ≤ 0 := not_lt.1 hle
    have hx0 : ‖x‖ ≤ 0 := le_trans hx2 (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) (by positivity)) (by linarith))
    exact hxne (norm_le_zero_iff.1 hx0)
  have hne : aC ls H 0 ≠ 0 := by
    intro h0
    rw [hm, h0, norm_zero, zero_mul] at hmpos
    exact lt_irrefl _ hmpos
  have hTD : TaylorDomination μ1 (2 * κ1 + 1) (1 / 4) H 0 := by
    refine ⟨by linarith, ?_, ls, by simpa [Nat.lt_succ_iff] using hls, hne, fun t ht => ?_⟩
    · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      exact hHd
    · have hEt : ‖E t‖ ≤ κ1 * (m + τ) := by
        calc ‖E t‖ ≤ κ1 * ‖aC l1 E 0‖ * (1 / 4) ^ l1 := hEsup t ht
          _ = κ1 * (‖aC l1 E 0‖ * (1 / 4) ^ l1) := by ring
          _ ≤ κ1 * (m + τ) := mul_le_mul_of_nonneg_left (hEl l1 hl1) (by linarith)
      have hsum : ‖H t‖ ≤ ‖E t‖ + ‖H t - E t‖ := by
        calc ‖H t‖ = ‖E t + (H t - E t)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h3 : κ1 * (m + τ) ≤ κ1 * (2 * m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 := hT t ht
      calc ‖H t‖ ≤ (2 * κ1 + 1) * m := by nlinarith
        _ = (2 * κ1 + 1) * ‖aC ls H 0‖ * (1 / 4) ^ ls := by rw [hm]; ring
  exact taylorDomination_of_shift hTD

end ZilberPinkModularCurves.A.PeriodicPolynomialIndependence

namespace ZilberPinkModularCurves.A

open Complex Metric ZilberPinkModularCurves.A.PeriodicPolynomialIndependence

theorem taylorDominationHalfStrip_holds : ZilberPinkModularCurves.A.TaylorDominationHalfStrip := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := span_consts g hg
  obtain ⟨μ1, κ1, hB⟩ := ZilberPinkModularCurves.A.taylorDominationSpan_holds ((δ + 1) * (K + 1)) (bf δ K) {v : ℂ | -1 < v.im} {0}
    (1 / 4) omega_open omega_conn (fun i => (differentiable_bf δ K i).differentiableOn) isCompact_singleton
    (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_sub_omega) (linearIndependent_bf δ K)
  set Q : ℝ := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with hC1
  set D : ℝ := 4 * Q + 2 * C1 * |κ1| * 4 ^ μ1 + 1 with hD
  have hK0' : 0 ≤ K0 := by linarith
  have hC1n : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two hK0')
    (by positivity))
  have hQ0 : 0 < Q := Real.exp_pos _
  have hX : 0 ≤ 2 * C1 * |κ1| * 4 ^ μ1 := by positivity
  have hDpos : 0 < D := by linarith
  set r1 : ℝ := D⁻¹ with hr1
  have hr1pos : 0 < r1 := inv_pos.2 hDpos
  set S : ℝ := -Real.log r1 / (2 * Real.pi) with hSdef
  obtain ⟨μ2, κ2, hC⟩ := ZilberPinkModularCurves.A.taylorDominationCompact_holds ((δ + 1) * N) (powerExpFamily (δ := δ) g) UpperHalfPlaneSet₅ (CompactStripPart S) (1 / 4)
    ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open hc_conn (differentiableOn_hfam g hg) (isCompact_compactStripPart S) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_Hc_of_mem_Kc S hζ)
  refine ⟨max μ1 μ2, max (2 * κ1 + 1) κ2, fun w hw ζ hζ => ?_⟩
  obtain ⟨hre1, hre2, him⟩ := hζ
  by_cases hsmall : ‖ee ζ‖ ≤ r1
  · have hqD : ‖ee ζ‖ * D ≤ 1 := by
      calc ‖ee ζ‖ * D ≤ r1 * D := mul_le_mul_of_nonneg_right hsmall hDpos.le
        _ = 1 := inv_mul_cancel₀ hDpos.ne'
    have hn := norm_nonneg (ee ζ)
    have hq1 : Real.exp 2 * ‖ee ζ‖ ≤ 1 / 4 := by
      have : ‖ee ζ‖ * (4 * Q) ≤ ‖ee ζ‖ * D := mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ]
      linarith
    have hq2 : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖ee ζ‖ * |κ1| * 4 ^ μ1 ≤ 1 / 2 := by
      have : ‖ee ζ‖ * (2 * C1 * |κ1| * 4 ^ μ1) ≤ ‖ee ζ‖ * D :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ, ← hC1]
      nlinarith
    exact ZilberPinkModularCurves.A.taylorDominationMono_holds _ _ _ _ _ _ _
      (small_case g hg K K0 hK0 hS μ1 κ1 hB w hw ζ him hq1 hq2) (le_max_left _ _)
      (le_max_left _ _)
  · have hlt : r1 < Real.exp (-2 * Real.pi * ζ.im) := by
      rw [← ZilberPinkModularCurves.norm_expTwoPiI₄]
      exact lt_of_not_ge hsmall
    have hlog : Real.log r1 < -2 * Real.pi * ζ.im := by
      have := Real.log_lt_log hr1pos hlt
      rwa [Real.log_exp] at this
    have hpi := Real.pi_pos
    have hK : ζ ∈ CompactStripPart S := by
      refine ⟨hre1, hre2, him, ?_⟩
      rw [hSdef, le_div_iff₀ (by positivity)]
      linarith
    have hw' : ∃ u ∈ UpperHalfPlaneSet₅, ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
        powerExpFamily (δ := δ) g p u ≠ 0 := by
      obtain ⟨u, hu, h⟩ := hw
      exact ⟨u, hu, by rwa [sum_mul_hfam_eq]⟩
    have h := hC _ hw' ζ hK
    simp only [sum_mul_hfam_eq] at h
    exact ZilberPinkModularCurves.A.taylorDominationMono_holds _ _ _ _ _ _ _ h (le_max_right _ _) (le_max_right _ _)

end ZilberPinkModularCurves.A
