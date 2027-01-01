import Ising.PaperII.Arithmetic.Folding.Clauses
import Ising.PaperII.Arithmetic.Folding.Measure
import Ising.PaperII.Arithmetic.Folding.Fold
import Ising.PaperII.Pressure.LeeYang.Limit
import Ising.PaperII.Arithmetic.Locality.Torus
import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.PaperII.Pressure.Analyticity.Series
import Ising.PaperII.MagneticField.Response.Field
import Ising.PaperII.Supplements.Appendices.AdditionalClauses

set_option autoImplicit false

/-!
# Paper II: short clauses found by the line-by-line audit (sections 6-7 and proof steps)

The audit of 2026-12-16 read sections 1-8 from beginning to end and compared every clause with the
library. No labelled statement was missing; the clauses stated here are short assertions in the
running text and in proofs. The statements and proofs were written by the auditor.
-/

open Filter Topology MeasureTheory Polynomial

namespace Ising3D

/-- (Section 6, l.398-399) "the convergence of the pressure at ξ₀ need not extend to 𝓑 there": it
fails where m_sp > 0; for every K > K_c, without this hypothesis:
`p2Y_pressure_converges_calB_diverges` -/
theorem p2Y_calB_diverges (K : ℝ) (hK : 0 ≤ K) (hm : 0 < spontaneousMagnetization K) :
    ¬ Summable fun n : ℕ ↦ exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) := by
  intro hs
  have hs2 : Summable fun n : ℕ ↦ exAE_M (n + 1) K := (hs.mul_left 2).congr fun n ↦ by
    rw [exAE_M, ite_eq_right (Nat.succ_ne_zero n)]; ring
  have hb : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, exAE_M j K ≤ ∑' n : ℕ, exAE_M (n + 1) K := fun n ↦ by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simpa [add_comm] using hs2.sum_le_tsum (Finset.range n) fun i _ ↦ exAP_M_nonneg K hK (i + 1)
  have h0 : Tendsto (fun n : ℕ ↦ (∑' n : ℕ, exAE_M (n + 1) K) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 n, exAE_M j K) / Real.sqrt n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg (Finset.sum_nonneg fun j _ ↦ exAP_M_nonneg K hK j)
      (Real.sqrt_nonneg _)) (fun n ↦ div_le_div_of_nonneg_right (hb n) (Real.sqrt_nonneg _)) h0
  have h2 := tendsto_nhds_unique h1 (p2S_partial_sums K hK).2.1
  have h3 : 0 < spontaneousMagnetization K / Real.Gamma (3 / 2) :=
    div_pos hm (Real.Gamma_pos_of_pos (by norm_num))
  linarith

/-- (Section 6, l.361-364, 369-370) "we can take the limit in both lines of
(eq:finite-field-response)"; "differentiating the limiting pressure gives the same two functions
as taking the limits of the finite-volume derivatives" -/
theorem p2Y_response_limit (K : ℝ) (hK : 0 < K) (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)]
    (hℓ : Tendsto ℓ atTop atTop) (h : ℝ) (hh : h ≠ 0) :
    Tendsto (fun j ↦ deriv (fun h' ↦ p2E_psi (ℓ j) K h') h) atTop (𝓝 (exAG_mag K h)) ∧
    Tendsto (fun j ↦ deriv (deriv fun h' ↦ p2E_psi (ℓ j) K h') h) atTop
      (𝓝 (deriv (exAG_mag K) h)) := by
  obtain ⟨hw0, hw1⟩ := p2H_sech_mem h hh
  set w := 1 / Real.cosh h ^ 2 with hw
  have hwabs : |w| < 1 := by rw [abs_of_pos hw0]; exact hw1
  have hd : 0 < exAE_d K := by
    have : exAE_y K < 1 := by rw [exAE_y, Real.exp_lt_one_iff]; linarith
    rw [exAE_d]; linarith
  have hdiv : exAE_d K / Real.cosh h ^ 2 = exAE_d K * w := by rw [hw]; ring
  obtain ⟨hl1, hl2⟩ := p2E_trace_limit_real K hK ℓ hℓ w hwabs
  rw [hl2] at hl1
  constructor
  · rw [(p2H_magnetization K hK.le h hh).2.2]
    refine (hl1.const_mul (Real.tanh h)).congr fun j ↦ ?_
    rw [(p2E_field_response_one (ℓ j) K hK h).deriv, hdiv]
  · obtain ⟨-, hsus⟩ := p2H_susceptibility K hK h hh
    rw [hsus.deriv]
    have hxi : |exAE_d K * w| < exAE_d K := by
      rw [abs_of_pos (mul_pos hd hw0)]; nlinarith
    obtain ⟨-, hB⟩ := p2H_hasDerivAt_AisoB K hK (exAE_d K * w) hxi
    -- the ξ-derivative of the finite trace, through the complex resolvent
    have hder : ∀ j, (((exAE_d K * deriv (p2E_trace (ℓ j) K) (exAE_d K * w) : ℝ)) : ℂ) =
        deriv (p2E_resC (ℓ j) K) (w : ℂ) := by
      intro j
      have hden : ∀ ζ ∈ exAH_zeros (ℓ j) K, 1 - exAE_d K * w * p2E_alpha K ζ ≠ 0 := by
        intro ζ hζ
        have h1 := p2E_res_denominator_pos (ℓ j) K hK.le w hw1.le ζ hζ
        have h2 := p2E_d_mul_alpha K hK.ne' ζ
        rw [show exAE_d K * w * p2E_alpha K ζ = w * (exAE_d K * p2E_alpha K ζ) by ring, h2]
        exact h1.ne'
      have h3 := (p2E_hasDerivAt_trace (ℓ j) K _ hden).differentiableAt.hasDerivAt
      have h4 : HasDerivAt (fun x : ℝ ↦ p2E_trace (ℓ j) K (exAE_d K * x))
          (exAE_d K * deriv (p2E_trace (ℓ j) K) (exAE_d K * w)) w := by
        have := h3.comp w ((hasDerivAt_id w).const_mul (exAE_d K))
        refine this.congr_deriv ?_
        ring
      have h5 := h4.ofReal_comp
      have hdC : DifferentiableAt ℂ (p2E_resC (ℓ j) K) (w : ℂ) := by
        have hb : ‖(w : ℂ)‖ < 1 := by rwa [Complex.norm_real]
        have h6 : AnalyticAt ℂ (p2E_resC (ℓ j) K) (w : ℂ) := by
          have hs : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum
              (fun n : ℕ ↦ (p2E_mom (ℓ j) K n : ℂ) * z ^ n) (p2E_resC (ℓ j) K z) := fun z hz ↦
            p2E_resC_hasSum (ℓ j) K hK.le z (mem_ball_zero_iff.1 hz).le
          have hc : ∀ n, ‖(p2E_mom (ℓ j) K n : ℂ)‖ * (1 : ℝ) ^ n ≤ 1 := fun n ↦ by
            rw [one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (p2E_mom_nonneg (ℓ j) K hK.le n)]
            exact p2E_mom_le_one (ℓ j) K hK.le n
          have h7 := (p2M_ser_hasDerivAt (𝕜 := ℂ) _ 1 1 one_pos hc)
          have h8 : DifferentiableOn ℂ (p2E_resC (ℓ j) K) (Metric.ball 0 1) := by
            intro z hz
            refine ((h7 z (mem_ball_zero_iff.1 hz)).2.differentiableAt.congr_of_eventuallyEq
              ?_).differentiableWithinAt
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
            exact ((hs x hx).tsum_eq).symm
          exact h8.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hb))
        exact h6.differentiableAt
      have h9 := hdC.hasDerivAt.comp_ofReal
      refine h5.unique (h9.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_))
      simp only
      rw [p2E_trace_eq_res (ℓ j) K hK.ne', p2E_resC_ofReal]
    have hlimC := ((p2E_trace_limit K hK.le ℓ hℓ w hw1).2).tendsto_at
      (x := (w : ℂ)) (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hw0])
    have hval : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (exAE_M (n + 1) K : ℂ) * (w : ℂ) ^ n) =
        ((2 * exAE_d K * deriv (exAG_AisoB (exAE_y K)) (exAE_d K * w) : ℝ) : ℂ) := by
      rw [hB.deriv, ← tsum_mul_left, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [exAE_M, ite_eq_right (Nat.succ_ne_zero n)]
      push_cast; ring
    rw [hval] at hlimC
    have hlimR : Tendsto (fun j ↦ exAE_d K * deriv (p2E_trace (ℓ j) K) (exAE_d K * w)) atTop
        (𝓝 (2 * exAE_d K * deriv (exAG_AisoB (exAE_y K)) (exAE_d K * w))) := by
      have := (Complex.continuous_re.tendsto _).comp (hlimC.congr fun j ↦ (hder j).symm)
      simpa [Function.comp_def] using this
    have hfin := (hl1.const_mul w).sub (hlimR.const_mul (2 * Real.tanh h ^ 2 * w))
    refine (hfin.congr fun j ↦ ?_).trans_eq ?_
    · rw [(p2E_field_response_two (ℓ j) K hK h).deriv, hdiv]; ring
    · congr 1; ring

/-- (Section 6, l.366-368) ξ ∂_ξ 𝓕 = 𝓑 as an identity of analytic functions of w, |w| < 1 (ξ = ξ₀ w)
-/
theorem p2Y_euler_derivative (K : ℝ) (hK : 0 ≤ K) (w : ℂ) (hw : ‖w‖ < 1) :
    let F : ℂ → ℂ := fun w ↦ ∑' n : ℕ, (aeval (exAE_y K) (exAE_B (n + 1)) / ((n : ℝ) + 1) : ℝ) *
      ((exAE_d K : ℂ) * w) ^ (n + 1)
    AnalyticAt ℂ F w ∧
      w * deriv F w = ∑' n : ℕ, (aeval (exAE_y K) (exAE_B (n + 1)) : ℝ) *
        ((exAE_d K : ℂ) * w) ^ (n + 1) := by
  intro F
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else ((exAE_M n K / (2 * n) : ℝ) : ℂ)
  have hc : ∀ n, ‖c n‖ * (1 : ℝ) ^ n ≤ 1 := by
    intro n
    rw [one_pow, mul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c]
    · have h1 := exAP_M_nonneg K hK n
      have h2 := exAP_M_le_one K hK n
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [c, hn.ne', ite_false]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_le_one (by positivity)]
      linarith
  have hserF : ∀ z : ℂ, ‖z‖ < 1 → p2M_ser c z = F z := by
    intro z hz
    have hs : Summable fun n ↦ c n * z ^ n := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n ↦ ?_
      rw [norm_mul, norm_pow]
      have := hc n; rw [one_pow, mul_one] at this
      exact mul_le_of_le_one_left (by positivity) this
    rw [p2M_ser, hs.tsum_eq_zero_add]
    simp only [c, ite_true, zero_mul, zero_add, Nat.succ_ne_zero, ite_false, F]
    refine tsum_congr fun n ↦ ?_
    rw [exAE_M, ite_eq_right (Nat.succ_ne_zero n)]
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast; rw [mul_pow]; field_simp
  obtain ⟨hsum, hder⟩ := p2M_ser_hasDerivAt (𝕜 := ℂ) c 1 1 one_pos hc w hw
  have hev : ∀ z ∈ Metric.ball (0 : ℂ) 1, p2M_ser c z = F z := fun z hz ↦
    hserF z (mem_ball_zero_iff.1 hz)
  have hdF : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    intro z hz
    refine ((p2M_ser_hasDerivAt (𝕜 := ℂ) c 1 1 one_pos hc z
      (mem_ball_zero_iff.1 hz)).2.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx using (hev x hx).symm
  have hwm : Metric.ball (0 : ℂ) 1 ∈ 𝓝 w :=
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
  refine ⟨hdF.analyticAt hwm, ?_⟩
  have hd2 : HasDerivAt F _ w := hder.congr_of_eventuallyEq (by
    filter_upwards [hwm] with x hx using (hev x hx).symm)
  rw [hd2.deriv, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [c, Nat.succ_ne_zero, ite_false]
  rw [exAE_M, ite_eq_right (Nat.succ_ne_zero n)]
  have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast; rw [mul_pow, pow_succ w n]; field_simp

/-- (Section 7, l.17-22) complex field: the all-plus weight never vanishes, and the zeros of the
partition function in the fugacity plane are the zeros of Q_V; as an equality of sets:
`p2Y_zeros_fugacity` -/
theorem p2Y_complex_field (L : ℕ) [NeZero L] (K : ℝ) (h : ℂ) :
    let Z : ℂ := ∑ S : Finset (InfraSite L), Complex.exp ((K : ℂ) * ∑ b : InfraSite L × Fin 3,
      ((spin S b.1 * spin S (b.1 + infraUnit L b.2) : ℝ) : ℂ) + h * ∑ x, ((spin S x : ℝ) : ℂ))
    Z = Complex.exp ((3 * K + h) * (L : ℂ) ^ 3) *
        ((exAH_QR L K).map (algebraMap ℝ ℂ)).eval (Complex.exp (-2 * h)) ∧
      (Z = 0 ↔ Complex.exp (-2 * h) ∈ exAH_zeros L K) := by
  intro Z
  have h1 : Z = Complex.exp ((3 * K + h) * (L : ℂ) ^ 3) *
      ((exAH_QR L K).map (algebraMap ℝ ℂ)).eval (Complex.exp (-2 * h)) := by
    change (∑ S : Finset (InfraSite L), _) = _
    rw [show (exAH_QR L K).map (algebraMap ℝ ℂ) = p2H_QC L K from rfl, p2H_QC_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, exAH_pt_sum_pair, exAH_pt_sum_site, exAE_y]
    push_cast
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  refine ⟨h1, ?_⟩
  rw [h1, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), exAH_zeros, mem_aroots']
  have hne : (exAH_QR L K).map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h0
    have h2 := p2E_QR_eval_one_pos L K
    have h3 := congrArg (fun p : ℂ[X] ↦ p.eval (((1 : ℝ)) : ℂ)) h0
    simp only [eval_zero] at h3
    rw [show (((1 : ℝ)) : ℂ) = algebraMap ℝ ℂ 1 from rfl, eval_map_algebraMap,
      aeval_algebraMap_apply] at h3
    have h4 : (aeval (1 : ℝ)) (exAH_QR L K) = 0 := (algebraMap ℝ ℂ).injective (by rw [h3, map_zero])
    rw [coe_aeval_eq_eval] at h4
    linarith
  rw [eval_map_algebraMap]
  exact ⟨fun h ↦ ⟨hne, h⟩, fun h ↦ h.2⟩

/-- (Section 4, l.464) at y = 1 and real t > 0, p = t/(1+t) is the probability of a minus spin -/
theorem p2Y_minus_probability (L : ℕ) [NeZero L] (h : ℝ) (o : InfraSite L) :
    p2E_gibbs L 0 h (fun S ↦ if o ∈ S then 1 else 0) =
      Real.exp (-2 * h) / (1 + Real.exp (-2 * h)) := by
  classical
  set t := Real.exp (-2 * h) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have hw : ∀ S, p2E_weight L 0 h S = Real.exp (h * (L : ℝ) ^ 3) * ∏ _i ∈ S, t := fun S ↦ by
    rw [p2E_weight_eq_monomial]; simp [exAE_y, ht]
  have hZ : exAH_Z L 0 h = Real.exp (h * (L : ℝ) ^ 3) * (1 + t) ^ (L ^ 3) := by
    rw [p2E_Z_eq_sum_weight, Finset.sum_congr rfl fun S _ ↦ hw S, ← Finset.mul_sum]
    have := p2C_sum_superset (fun _ : InfraSite L ↦ t) ∅
    simp only [Finset.empty_subset, Finset.filter_true, Finset.prod_empty, one_mul,
      Finset.compl_empty] at this
    rw [this, Finset.prod_const, Finset.card_univ, bulkModTwo_card_site]
  have hN : ∑ S : Finset (InfraSite L), (if o ∈ S then (1 : ℝ) else 0) * p2E_weight L 0 h S =
      Real.exp (h * (L : ℝ) ^ 3) * (t * (1 + t) ^ (L ^ 3 - 1)) := by
    have := p2C_sum_superset (fun _ : InfraSite L ↦ t) {o}
    simp only [Finset.singleton_subset_iff, Finset.prod_singleton] at this
    rw [Finset.prod_const, Finset.card_compl, bulkModTwo_card_site, Finset.card_singleton] at this
    rw [← this, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hw]; split_ifs <;> simp
  have hV : L ^ 3 = (L ^ 3 - 1) + 1 := by
    have : 0 < L ^ 3 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) 3
    omega
  have hp : (1 + t) ^ (L ^ 3) = (1 + t) ^ (L ^ 3 - 1) * (1 + t) := by
    conv_lhs => rw [hV]
    exact pow_succ _ _
  rw [p2E_gibbs, hN, hZ, hp]
  have h1 : (1 + t) ≠ 0 := by positivity
  have h2 := Real.exp_ne_zero (h * (L : ℝ) ^ 3)
  have h3 : (1 + t) ^ (L ^ 3 - 1) ≠ 0 := pow_ne_zero _ h1
  generalize (1 + t) ^ (L ^ 3 - 1) = q at h3 ⊢
  field_simp

/-- (Section 7, l.243-253) two inequalities in the proof of cor:zero-field-remainder; the last step
for m_sp = 0 is `p2Y_tauberian_little_o` -/
theorem p2Y_tauberian_squeeze (K : ℝ) (hK : 0 ≤ K) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ ∑ j ∈ Finset.Icc 1 n, exAE_M j K ∧
      ∑ j ∈ Finset.Icc 1 n, exAE_M j K ≤
        Real.exp 1 * ∑' j : ℕ, exAE_M (j + 1) K * Real.exp (-((j + 1 : ℕ) : ℝ) / n)) ∧
    ∀ k n N : ℕ, k < n → n < N →
      (∑ j ∈ Finset.Icc 1 N, exAE_M j K - ∑ j ∈ Finset.Icc 1 n, exAE_M j K) / ((N : ℝ) - n) ≤
          exAE_M n K ∧
        exAE_M n K ≤
          (∑ j ∈ Finset.Icc 1 n, exAE_M j K - ∑ j ∈ Finset.Icc 1 k, exAE_M j K) /
            ((n : ℝ) - k) := by
  have hM := exAP_M_nonneg K hK
  have hA := exAP_M_antitone K hK
  constructor
  · intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨Finset.sum_nonneg fun j _ ↦ hM j, ?_⟩
    set q := Real.exp (-(1 : ℝ) / n) with hq
    have hq1 : q < 1 := by
      rw [hq, Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by norm_num) hn0
    have hterm : ∀ j : ℕ, exAE_M (j + 1) K * Real.exp (-((j + 1 : ℕ) : ℝ) / n) =
        exAE_M (j + 1) K * q ^ (j + 1) := fun j ↦ by
      rw [hq, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    have hs : Summable fun j : ℕ ↦ exAE_M (j + 1) K * Real.exp (-((j + 1 : ℕ) : ℝ) / n) := by
      simp only [hterm]
      exact (summable_nat_add_iff 1).2 ((exAP_main_J114 K hK).1 q (Real.exp_pos _).le hq1)
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, ← tsum_mul_left]
    refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_)
      ((hs.mul_left (Real.exp 1)).sum_le_tsum (Finset.range n) fun i _ ↦ ?_)
    · rw [add_comm 1 j]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ n := by
        have := Finset.mem_range.1 hj; exact_mod_cast (by omega : j + 1 ≤ n)
      have h1 : 1 ≤ Real.exp 1 * Real.exp (-((j + 1 : ℕ) : ℝ) / n) := by
        rw [← Real.exp_add, Real.one_le_exp_iff, neg_div]
        have := (div_le_one hn0).2 hj1
        linarith
      nlinarith [hM (j + 1)]
    · have := hM (i + 1); positivity
  · intro k n N hk hN
    have key : ∀ a b : ℕ, a ≤ b →
        ∑ j ∈ Finset.Icc 1 b, exAE_M j K - ∑ j ∈ Finset.Icc 1 a, exAE_M j K =
        ∑ j ∈ Finset.Ioc a b, exAE_M j K := by
      intro a b hab
      rw [sub_eq_iff_eq_add, add_comm, ← Finset.sum_union]
      · congr 1; ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      · rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hk' : (0 : ℝ) < (n : ℝ) - k := by have : (k : ℝ) < n := by exact_mod_cast hk
                                           linarith
    have hN' : (0 : ℝ) < (N : ℝ) - n := by have : (n : ℝ) < N := by exact_mod_cast hN
                                           linarith
    constructor
    · rw [div_le_iff₀ hN', key n N hN.le]
      refine (Finset.sum_le_card_nsmul _ _ (exAE_M n K) fun j hj ↦
        hA (Finset.mem_Ioc.1 hj).1.le).trans_eq ?_
      rw [Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hN.le, mul_comm]
    · rw [le_div_iff₀ hk', key k n hk.le]
      refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _ (exAE_M n K) fun j hj ↦
        hA (Finset.mem_Ioc.1 hj).2)
      rw [Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hk.le, mul_comm]

/-- the difference quotient of a sequence with S_n/√n → ℓ along u_n ~ a n -/
theorem p2Y_difference_quotient (S : ℕ → ℝ) (l a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1)
    (hS : Tendsto (fun n : ℕ ↦ S n / Real.sqrt n) atTop (𝓝 l)) (u : ℕ → ℕ)
    (hu : Tendsto u atTop atTop) (hua : Tendsto (fun n : ℕ ↦ (u n : ℝ) / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * ((S (u n) - S n) / ((u n : ℝ) - n))) atTop
      (𝓝 (l * (1 / (1 + Real.sqrt a)))) := by
  have h1 := ((hS.comp hu).mul ((Real.continuous_sqrt.tendsto a).comp hua)).sub hS
  have h2 := h1.div (hua.sub_const 1) (sub_ne_zero.2 ha1)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hs1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have e : (l * Real.sqrt a - l) / (a - 1) = l * (1 / (1 + Real.sqrt a)) := by
    have h3 : a - 1 ≠ 0 := sub_ne_zero.2 ha1
    have h4 : 1 + Real.sqrt a ≠ 0 := by positivity
    rw [div_eq_iff h3]
    field_simp
    linear_combination l * hs1
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hu.eventually_gt_atTop 0] with n hn hun
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : (0 : ℝ) < u n := by exact_mod_cast hun
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsu : 0 < Real.sqrt (u n) := Real.sqrt_pos.2 hu0
  have hn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  simp only [Function.comp_apply, Pi.div_apply]
  rw [Real.sqrt_div hu0.le, div_mul_div_cancel₀ hsu.ne', ← sub_div,
    show (u n : ℝ) / n - 1 = ((u n : ℝ) - n) / n by field_simp, div_div_div_eq, ← mul_div_assoc]
  by_cases hz : (u n : ℝ) - n = 0
  · simp [hz]
  · rw [div_eq_div_iff (mul_ne_zero hsn.ne' hz) hz]
    linear_combination (-(S (u n) - S n) * ((u n : ℝ) - n)) * hn2

/-- (Section 7, l.254-256) the limits of the two outer expressions times √n -/
theorem p2Y_tauberian_limits (K c : ℝ) (hK : 0 ≤ K) (hc : 1 < c) :
    let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, exAE_M j K
    Tendsto (fun n : ℕ ↦ Real.sqrt n * ((S ⌊c * n⌋₊ - S n) / ((⌊c * n⌋₊ : ℝ) - n))) atTop
        (𝓝 (2 * spontaneousMagnetization K / Real.sqrt Real.pi * (1 / (1 + Real.sqrt c)))) ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt n * ((S n - S ⌊(n : ℝ) / c⌋₊) / ((n : ℝ) - ⌊(n : ℝ) / c⌋₊)))
        atTop (𝓝 (2 * spontaneousMagnetization K / Real.sqrt Real.pi *
          (Real.sqrt c / (1 + Real.sqrt c)))) := by
  intro S
  have hc0 : 0 < c := by linarith
  have hS := (p2S_partial_sums K hK).2.1
  rw [(p2S_partial_sums K hK).2.2] at hS
  have hfl : ∀ a : ℝ, 0 < a →
      Tendsto (fun n : ℕ ↦ (⌊a * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 a) := fun a ha ↦
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  constructor
  · exact p2Y_difference_quotient S _ c hc0 hc.ne' hS _ (tendsto_nat_floor_mul_atTop c hc0)
      (hfl c hc0)
  · have hi : 0 < c⁻¹ := inv_pos.2 hc0
    have h := p2Y_difference_quotient S _ c⁻¹ hi (inv_lt_one_of_one_lt₀ hc).ne hS _
      (tendsto_nat_floor_mul_atTop c⁻¹ hi) (hfl c⁻¹ hi)
    have e : 1 / (1 + Real.sqrt c⁻¹) = Real.sqrt c / (1 + Real.sqrt c) := by
      have := Real.sqrt_pos.2 hc0
      rw [Real.sqrt_inv]; field_simp; ring
    rw [e] at h
    refine h.congr fun n ↦ ?_
    rw [show c⁻¹ * (n : ℝ) = (n : ℝ) / c by rw [div_eq_inv_mul], ← neg_sub (S n), ← neg_sub (n : ℝ),
      neg_div_neg_eq]

/-- (Section 6, l.317-320) the choice h = A log ℒ/ℒ, ℒ = log(1/δ): θ_h ≥ h/A and δ^{θ_h} ≤ 1/ℒ;
for small δ and with the third estimate: `p2Y_choice_of_h` -/
theorem p2Y_theta_bounds (A δ : ℝ) (hA : 0 < A) (hδ : 0 < δ) (h ℒ : ℝ)
    (hℒ : ℒ = Real.log (1 / δ)) (hℒ1 : 1 < ℒ)
    (hh : h = A * Real.log ℒ / ℒ) (hhA : h < A) :
    h / A ≤ h / (A - h) ∧ δ ^ (h / (A - h)) ≤ 1 / ℒ := by
  have hL0 : 0 < ℒ := by linarith
  have hlog : 0 < Real.log ℒ := Real.log_pos hℒ1
  have hh0 : 0 < h := by rw [hh]; positivity
  have h1 : h / A ≤ h / (A - h) := div_le_div_of_nonneg_left hh0.le (by linarith) (by linarith)
  refine ⟨h1, ?_⟩
  have h2 : Real.log δ = -ℒ := by rw [hℒ, one_div, Real.log_inv]; ring
  have h3 : h / A = Real.log ℒ / ℒ := by rw [hh]; field_simp
  rw [Real.rpow_def_of_pos hδ, h2, one_div]
  nth_rewrite 2 [← Real.exp_log hL0]
  rw [← Real.exp_neg]
  refine Real.exp_le_exp.2 ?_
  have h4 : Real.log ℒ ≤ ℒ * (h / (A - h)) := by
    calc Real.log ℒ = ℒ * (h / A) := by rw [h3]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hL0.le
  linarith

/-- (Section 4, l.226-229) norm and trace over a field L_i = E[Z]/(P_i), for one irreducible P_i;
the factorization over Q_V = ∏ P_i^{e_i} is `p2Y_norm_trace_factors` -/
theorem p2Y_norm_trace_field {F : Type*} [Field F] [CharZero F] (f : F[X])
    (hf : Irreducible f) (p : F[X]) :
    algebraMap F (AlgebraicClosure F) (Algebra.norm F (AdjoinRoot.mk f p)) =
        ((f.aroots (AlgebraicClosure F)).map fun r ↦ aeval r p).prod ∧
      algebraMap F (AlgebraicClosure F) (Algebra.trace F (AdjoinRoot f) (AdjoinRoot.mk f p)) =
        ((f.aroots (AlgebraicClosure F)).map fun r ↦ aeval r p).sum := by
  classical
  have : Fact (Irreducible f) := ⟨hf⟩
  have : FiniteDimensional F (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have hnd : (f.aroots (AlgebraicClosure F)).Nodup := nodup_roots (hf.separable.map)
  let e := AdjoinRoot.equiv (AlgebraicClosure F) F f hf.ne_zero
  have he : ∀ σ : AdjoinRoot f →ₐ[F] AlgebraicClosure F,
      σ (AdjoinRoot.mk f p) = aeval (e σ : AlgebraicClosure F) p := fun σ ↦ by
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]; rfl
  have hset : ∀ x, x ∈ (f.aroots (AlgebraicClosure F)).toFinset ↔
      x ∈ f.aroots (AlgebraicClosure F) :=
    fun x ↦ Multiset.mem_toFinset
  constructor
  · rw [Algebra.norm_eq_prod_embeddings F (AlgebraicClosure F)]
    rw [Fintype.prod_congr _ _ he, e.prod_comp (fun x ↦ aeval (x : AlgebraicClosure F) p)]
    have h := Finset.prod_subtype (F := Multiset.Subtype.fintype _)
      (f.aroots (AlgebraicClosure F)).toFinset hset
      (fun x ↦ aeval x p)
    have h' : (f.aroots (AlgebraicClosure F)).toFinset.prod (fun x ↦ aeval x p) =
        ((f.aroots (AlgebraicClosure F)).map fun r ↦ aeval r p).prod := by
      rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
    rw [← h', h]
  · rw [trace_eq_sum_embeddings (AlgebraicClosure F)]
    rw [Fintype.sum_congr _ _ he, e.sum_comp (fun x ↦ aeval (x : AlgebraicClosure F) p)]
    have h := Finset.sum_subtype (F := Multiset.Subtype.fintype _)
      (f.aroots (AlgebraicClosure F)).toFinset hset
      (fun x ↦ aeval x p)
    have h' : (f.aroots (AlgebraicClosure F)).toFinset.sum (fun x ↦ aeval x p) =
        ((f.aroots (AlgebraicClosure F)).map fun r ↦ aeval r p).sum := by
      rw [Finset.sum, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
    rw [← h', h]

/-- (Section 4, l.220-229) the fields of the factorization `Q_V = ∏ P_i^{e_i}`: norm and trace over
`A_V` from the norms and traces over the `E[Z]/(P_i)` -/
theorem p2Y_norm_trace_factors (L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (P : ι → (RatFunc ℚ)[X]) (e : ι → ℕ)
    (hP : ∀ i ∈ s, (P i).Monic ∧ Irreducible (P i))
    (hQ : p2C_QE L = ∏ i ∈ s, P i ^ e i) (p : (RatFunc ℚ)[X]) :
    Algebra.norm (RatFunc ℚ) (AdjoinRoot.mk (p2C_QE L) p) =
        ∏ i ∈ s, Algebra.norm (RatFunc ℚ) (AdjoinRoot.mk (P i) p) ^ e i ∧
      Algebra.trace (RatFunc ℚ) (p2C_A L) (AdjoinRoot.mk (p2C_QE L) p) =
        ∑ i ∈ s, e i • Algebra.trace (RatFunc ℚ) (AdjoinRoot (P i)) (AdjoinRoot.mk (P i) p) := by
  have hinj := (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ))).injective
  obtain ⟨h1, h2⟩ := p2C_norm_trace_roots L (AlgebraicClosure (RatFunc ℚ))
    (IsAlgClosed.splits _) p
  have hr : p2C_roots L (AlgebraicClosure (RatFunc ℚ)) =
      ∑ i ∈ s, e i • (P i).aroots (AlgebraicClosure (RatFunc ℚ)) := by
    have h0 : (∏ i ∈ s,
        (P i ^ e i).map (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi ↦ ((((hP i hi).1.pow _).map _).ne_zero)
    change ((p2C_QE L).map _).roots = _
    rw [hQ, Polynomial.map_prod, roots_prod _ _ h0, Multiset.bind, Multiset.join]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_pow, roots_pow]
  constructor
  · refine hinj ?_
    rw [h1, hr, map_prod, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Multiset.coe_mapAddMonoidHom, Multiset.map_nsmul, Multiset.prod_nsmul, map_pow,
      (p2Y_norm_trace_field _ (hP i hi).2 p).1]
    rfl
  · refine hinj ?_
    rw [h2, hr, map_sum, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.sum_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Multiset.coe_mapAddMonoidHom, Multiset.map_nsmul, Multiset.sum_nsmul, map_nsmul,
      (p2Y_norm_trace_field _ (hP i hi).2 p).2]
    rfl
/-- (App. C l.107-109) boundary sizes six and ten; with 2J per boundary edge the first two
excitation energies are 12J and 20J -/
theorem p2Y_excitation_energies (J : ℝ) (hJ : 0 ≤ J) :
    let bd : Finset Site → ℕ := fun S ↦ ∑ i : Fin 3, (lowT_bdry i S).card
    let E : Finset Site → ℝ := fun S ↦ 2 * J * bd S
    (∀ x : Site, bd {x} = 6 ∧ E {x} = 12 * J) ∧
    (∀ (x : Site) (i : Fin 3), bd {x, x + unitVec i} = 10 ∧ E {x, x + unitVec i} = 20 * J) ∧
    ∀ S : Finset Site, S.Nonempty → 12 * J ≤ E S ∧ (S.card ≠ 1 → 20 * J ≤ E S) := by
  intro bd E
  have h2 : ∀ S, bd S = 2 * isoFld_half S := by
    intro S
    obtain ⟨a, ha⟩ := lowT_bdry_card_even 0 S
    obtain ⟨b, hb⟩ := lowT_bdry_card_even 1 S
    obtain ⟨c, hc⟩ := lowT_bdry_card_even 2 S
    change ∑ i : Fin 3, (lowT_bdry i S).card = _
    rw [Fin.sum_univ_three, isoFld_half]; omega
  have hE : ∀ S, E S = 4 * J * isoFld_half S := fun S ↦ by
    change 2 * J * (bd S : ℝ) = _; rw [h2]; push_cast; ring
  have h1 : ∀ x : Site, isoFld_half {x} = 3 := fun x ↦
    (p2T_first_excitations {x} (Finset.singleton_nonempty x)).2.1.2 (Finset.card_singleton x)
  refine ⟨fun x ↦ ⟨by rw [h2, h1], by rw [hE, h1]; push_cast; ring⟩, fun x i ↦ ?_, fun S hS ↦ ?_⟩
  · have h := (p2T_first_excitations {x} (Finset.singleton_nonempty x)).2.2.2 x i
    exact ⟨by rw [h2, h], by rw [hE, h]; push_cast; ring⟩
  · obtain ⟨h3, -, h5, -⟩ := p2T_first_excitations S hS
    rw [hE]
    have h3' : (3 : ℝ) ≤ isoFld_half S := by exact_mod_cast h3
    refine ⟨by nlinarith, fun hc ↦ ?_⟩
    have h5' : (5 : ℝ) ≤ isoFld_half S := by exact_mod_cast h5 hc
    nlinarith

/-- (Section 3, l.46) the exponent r = k - 6 s takes every integer value from -6 to 6 -/
theorem p2Y_exponent_range (r : ℤ) : (-6 ≤ r ∧ r ≤ 6) ↔
    ∃ k s : ℤ, 0 ≤ k ∧ k ≤ 6 ∧ (s = 0 ∨ s = 1) ∧ r = k - 6 * s := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total 0 r with h | h
    · exact ⟨r, 0, h, h2, Or.inl rfl, by ring⟩
    · exact ⟨r + 6, 1, by omega, by omega, Or.inr rfl, by ring⟩
  · rintro ⟨k, s, h1, h2, rfl | rfl, rfl⟩ <;> omega

end Ising3D
