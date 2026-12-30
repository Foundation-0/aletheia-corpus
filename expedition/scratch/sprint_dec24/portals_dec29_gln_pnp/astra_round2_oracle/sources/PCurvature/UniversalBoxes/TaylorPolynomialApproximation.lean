import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace PCurvatureTheory.Universal
open Filter Real Metric Polynomial

variable {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem iteratedDeriv_sum_eval (s : Finset κ) (p : κ → ℂ[X]) (v : κ → V) (n : ℕ) :
    iteratedDeriv n (fun z => ∑ k ∈ s, (p k).eval z • v k) = fun z => ∑ k ∈ s, (derivative^[n] (p k)).eval z • v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext z
    simp only [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact (HasDerivAt.fun_sum fun k _ => (Polynomial.hasDerivAt _ z).smul_const (v k)).deriv

theorem norm_taylor_le [CompleteSpace V] {u : ℂ → V} {c : ℂ} {r ε : ℝ} (hr : 0 < r) (hu : DifferentiableOn ℂ u (closedBall c r))
    (h : ∀ z ∈ closedBall c r, ‖u z‖ ≤ ε) (n : ℕ) : ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n u c‖ ≤ ε / r ^ n := by
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity), ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr (hu.diffContOnCl_ball le_rfl) fun z hz => h z (sphere_subset_closedBall hz)

theorem norm_taylor_sub_le [CompleteSpace V] {u : ℂ → V} {r ε : ℝ} (hr : 0 < r) (hu : DifferentiableOn ℂ u (closedBall 0 r))
    (s : Finset κ) (p : κ → ℂ[X]) (v : κ → V) (h : ∀ z ∈ closedBall 0 r, ‖u z - ∑ k ∈ s, (p k).eval z • v k‖ ≤ ε) (n : ℕ) :
    ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n u 0 - ∑ k ∈ s, (p k).coeff n • v k‖ ≤ ε / r ^ n := by
  have d : Differentiable ℂ fun z => ∑ k ∈ s, (p k).eval z • v k := by fun_prop
  refine le_of_eq_of_le (congrArg _ ?_) (norm_taylor_le hr (hu.sub d.differentiableOn) h n)
  rw [iteratedDeriv_sub (hu.analyticAt (closedBall_mem_nhds _ hr)).contDiffAt d.contDiff.contDiffAt, iteratedDeriv_sum_eval]
  simp [smul_sub, Finset.smul_sum, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, Nat.descFactorial_self, smul_smul, Nat.factorial_ne_zero]

theorem norm_coeff_le {p : ℂ[X]} {r ε : ℝ} (hr : 0 < r) (h : ∀ z ∈ closedBall 0 r, ‖p.eval z‖ ≤ ε) (n : ℕ) : ‖p.coeff n‖ ≤ ε / r ^ n := by
  simpa using norm_taylor_sub_le (u := fun _ => (0 : ℂ)) hr (differentiableOn_const _) {()} (fun _ => p) (fun _ => 1) (by simpa using h) n

theorem eventually_le_two_pow (C : ℝ) : ∀ᶠ N : ℕ in atTop, C ≤ 2 ^ N := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop C

theorem exists_polynomial (c : ℂ) {r B ε : ℝ} (hr : 0 < r) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ N ≠ 0, ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (closedBall c r) → (∀ z ∈ closedBall c r, ‖F z‖ ≤ B ^ N) →
      ∃ p : ℂ[X], p.natDegree ≤ m * N ∧ (∀ k, ‖p.coeff k‖ ≤ (m : ℝ) ^ N) ∧ ∀ z ∈ closedBall c (r / 2), ‖p.eval z - F z‖ ≤ ε ^ N := by
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (x := ε / (2 * B)) (by positivity) one_half_lt_one
  set R := 1 + (1 + ‖c‖) / r
  filter_upwards [eventually_ge_atTop d, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 ^ d * (B * R ^ d))] with m hm hS N hN F hF hb
  set a := fun n : ℕ => (n.factorial : ℂ)⁻¹ • iteratedDeriv n F c
  have ha {z : ℂ} {t : ℝ} (h : ‖z - c‖ / r ≤ t) (n) : ‖a n * (z - c) ^ n‖ ≤ B ^ N * t ^ n := by
    grw [norm_mul, norm_taylor_le hr hF hb n, ← h]
    exact le_of_eq (by rw [norm_pow]; ring)
  refine ⟨∑ n ∈ .range (d * N), C (a n) * (X - C c) ^ n, natDegree_sum_le_of_forall_le _ _ fun n hn => ?_, fun k => ?_, fun z hz => ?_⟩
  · grw [natDegree_C_mul_le, natDegree_pow, natDegree_X_sub_C, mul_one, (Finset.mem_range.1 hn).le, hm]
  · refine (norm_coeff_le (ε := (m : ℝ) ^ N) one_pos (fun z hz => ?_) k).trans (by simp)
    have h : ‖z - c‖ / r ≤ R := by grw [norm_sub_le, mem_closedBall_zero_iff.1 hz]; simp [R]
    have one : 1 ≤ R := le_add_of_nonneg_right (by positivity)
    rw [eval_finsetSum]
    refine (norm_sum_le_of_le _ (n := fun _ => B ^ N * R ^ (d * N)) fun n hn => ?_).trans ?_
    · simpa using (ha h n).trans (b := B ^ N * R ^ n) (c := B ^ N * R ^ (d * N)) (by grw [(Finset.mem_range.1 hn).le])
    · have : ((d * N : ℕ) : ℝ) ≤ 2 ^ (d * N) := mod_cast Nat.lt_two_pow_self.le
      grw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, this, ← hS]
      simp [mul_pow, pow_mul]
  · have h : ‖z - c‖ / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith [mem_closedBall_iff_norm.1 hz]
    have sum : HasSum (fun n => a n * (z - c) ^ n) (F z) := by
      refine (Complex.hasSum_taylorSeries_on_ball (hF.mono ball_subset_closedBall) (closedBall_subset_ball (half_lt_self hr) hz)).congr_fun fun n => ?_
      simp only [a, smul_eq_mul]; ring
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    calc _ ≤ _ := norm_sub_le_of_geometric_bound_of_hasSum one_half_lt_one (ha h) sum (d * N)
      _ = 2 * (B * (1 / 2) ^ d) ^ N := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ 2 ^ N * (B * (ε / (2 * B))) ^ N := by gcongr; exact le_self_pow₀ one_le_two hN
      _ = _ := by rw [← mul_pow]; congr 1; field_simp

end PCurvatureTheory.Universal
