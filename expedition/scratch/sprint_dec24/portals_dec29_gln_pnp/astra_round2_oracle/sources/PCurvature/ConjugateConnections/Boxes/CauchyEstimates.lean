import PCurvature.ConjugateConnections.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
namespace PCurvatureTheory.Conjugate.Boxes
open Polynomial Matrix Filter Topology Real Metric Finset
open scoped PowerSeries

variable {f g : ℂ → ℂ} {a x : ℂ} {R M t : ℝ}

theorem analytic_eval (p : ℂ[X]) (a : ℂ) : AnalyticAt ℂ (fun x => p.eval x) a := p.differentiable.analyticAt a

theorem seriesAt_mul (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) : seriesAt (fun x => f x * g x) a = seriesAt f a * seriesAt g a := by
  ext n
  simp only [seriesAt, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.cast_choose ℂ (mem_range_succ_iff.1 hk)]
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

theorem seriesAt_sub (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) : seriesAt (fun x => f x - g x) a = seriesAt f a - seriesAt g a := by
  ext n
  simp [seriesAt, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem seriesAt_sum {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) a) :
    seriesAt (fun x => ∑ i, f i x) a = ∑ i, seriesAt (f i) a := by
  ext n
  simp [seriesAt, iteratedDeriv_fun_sum fun i _ => (hf i).contDiffAt, sum_div]

theorem seriesAt_eval (p : ℂ[X]) (a : ℂ) : seriesAt (fun x => p.eval x) a = (taylor a p : ℂ[X]) := by
  ext n
  have : iteratedDeriv n (fun x => p.eval x) = fun x => (derivative^[n] p).eval x := by
    induction n with
    | zero => simp
    | succ n ih => ext x; simp [iteratedDeriv_succ, ih, Function.iterate_succ_apply', -Function.iterate_succ]
  simp [seriesAt, this, taylor_coeff, ← factorial_smul_hasseDeriv, n.factorial_ne_zero]

theorem analytic_row {μ κ : Type} [Fintype μ] (h : μ → ℂ[X]) {Z : ℂ → Matrix μ κ ℂ} (hZ : ∀ i j, AnalyticAt ℂ (Z · i j) a) (j : κ) :
    AnalyticAt ℂ (fun x => ((fun i => (h i).eval x) ᵥ* Z x) j) a :=
  Finset.analyticAt_fun_sum _ fun i _ => (analytic_eval _ _).mul (hZ i j)

theorem seriesAt_row {μ κ : Type} [Fintype μ] (h : μ → ℂ[X]) {Z : ℂ → Matrix μ κ ℂ} (hZ : ∀ i j, AnalyticAt ℂ (Z · i j) a) (j : κ) :
    seriesAt (fun x => ((fun i => (h i).eval x) ᵥ* Z x) j) a = ((fun i => ((taylor a (h i) : ℂ[X]) : ℂ⟦X⟧)) ᵥ* expansion Z a) j :=
  (seriesAt_sum fun i => (analytic_eval _ _).fun_mul (hZ i j)).trans <| sum_congr rfl fun i _ => by
    rw [seriesAt_mul (analytic_eval _ _) (hZ i j), seriesAt_eval]; rfl

theorem analytic_mul_const {μ κ : Type} [Fintype μ] {Z : ℂ → Matrix μ μ ℂ} (hZ : ∀ i j, AnalyticAt ℂ (Z · i j) a) (b : Matrix μ κ ℂ) (i j) :
    AnalyticAt ℂ (fun x => (Z x * b) i j) a := Finset.analyticAt_fun_sum _ fun k _ => (hZ i k).mul analyticAt_const

theorem expansion_mul_const {μ κ : Type} [Fintype μ] {Z : ℂ → Matrix μ μ ℂ} (hZ : ∀ i j, AnalyticAt ℂ (Z · i j) a) (b : Matrix μ κ ℂ) :
    expansion (fun x => Z x * b) a = expansion Z a * b.map PowerSeries.C := by
  refine Matrix.ext fun i j => (seriesAt_sum fun k => (hZ i k).fun_mul analyticAt_const).trans <| sum_congr rfl fun k _ => ?_
  rw [seriesAt_mul (hZ i k) analyticAt_const]
  exact congrArg _ (by simpa using seriesAt_eval (C (b k j)) a)

theorem norm_coeff_le (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall a R)) (hM : ∀ x ∈ closedBall a R, ‖f x‖ ≤ M) (k : ℕ) :
    ‖PowerSeries.coeff k (seriesAt f a)‖ ≤ M / R ^ k := by
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR (hf.differentiableOn.diffContOnCl_ball subset_rfl)
    fun z hz => hM z (sphere_subset_closedBall hz)
  rw [seriesAt, PowerSeries.coeff_mk, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity)]
  rwa [← mul_div_assoc]

def part (f : ℂ → ℂ) (a : ℂ) (n : ℕ) : ℂ[X] := taylor (-a) (PowerSeries.trunc n (seriesAt f a))

theorem eval_part (n : ℕ) : (part f a n).eval x = ∑ k ∈ range n, PowerSeries.coeff k (seriesAt f a) * (x - a) ^ k := by
  rw [part, taylor_eval, ← sub_eq_add_neg]
  exact PowerSeries.eval₂_trunc_eq_sum_range ..

theorem natDegree_part (n : ℕ) : (part f a n).natDegree ≤ n := by
  rw [part, natDegree_taylor, natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => by simp [PowerSeries.coeff_trunc, hk.le]

theorem norm_term_le (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall a R)) (hM : ∀ x ∈ closedBall a R, ‖f x‖ ≤ M)
    (hx : dist x a ≤ t * R) (k : ℕ) : ‖PowerSeries.coeff k (seriesAt f a) * (x - a) ^ k‖ ≤ M * t ^ k := by
  refine (norm_mul_le_of_le (norm_coeff_le hR hf hM k) (r₂ := (t * R) ^ k) ?_).trans (le_of_eq (by rw [mul_pow]; field_simp))
  rw [norm_pow, ← dist_eq_norm]
  gcongr

theorem norm_part_sub_le (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall a R)) (hM : ∀ x ∈ closedBall a R, ‖f x‖ ≤ M)
    (hx : dist x a ≤ t * R) (ht : t ≤ 1 / 2) (n : ℕ) : ‖(part f a n).eval x - f x‖ ≤ 2 * (M * t ^ n) := by
  have h := Complex.hasSum_taylorSeries_on_ball (hf.differentiableOn.mono ball_subset_closedBall) (z := x) (mem_ball.2 (by nlinarith))
  have le := norm_term_le hR hf hM hx
  rw [eval_part]
  refine (norm_sub_le_of_geometric_bound_of_hasSum (by linarith) le (h.congr_fun fun k => ?_) n).trans ?_
  · simp only [seriesAt, PowerSeries.coeff_mk, smul_eq_mul]; ring
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [(norm_nonneg _).trans (le n)]

theorem geom_le (ht : 0 ≤ t) (n : ℕ) : ∑ k ∈ range (n + 1), t ^ k ≤ (t + 1) ^ n := by
  rw [add_pow]
  refine sum_le_sum fun k hk => ?_
  rw [one_pow, mul_one]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.choose_pos (mem_range_succ_iff.1 hk))

theorem norm_coeff_part_le (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall a R)) (hM : ∀ x ∈ closedBall a R, ‖f x‖ ≤ M)
    (ht : 1 + ‖a‖ ≤ t * R) (n k : ℕ) : ‖(part f a n).coeff k‖ ≤ M * exp t ^ n := by
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (le_trans (by positivity) ht) hR
  have M0 := (norm_nonneg _).trans (hM a (mem_closedBall_self hR.le))
  suffices ∀ x ∈ closedBall (0 : ℂ) 1, ‖(part f a n).eval x‖ ≤ M * exp t ^ n by
    simpa [seriesAt_eval] using norm_coeff_le one_pos (fun x _ => analytic_eval _ x) this k
  intro x hx
  rw [eval_part]
  refine (norm_sum_le_of_le _ fun k _ => norm_term_le hR hf hM (t := t) ?_ k).trans ?_
  · linarith [dist_le_norm_add_norm x a, mem_closedBall_zero_iff.1 hx]
  rw [← mul_sum]
  gcongr
  refine le_trans ?_ ((geom_le t0 n).trans (by gcongr; exact add_one_le_exp t))
  simpa [sum_range_succ] using pow_nonneg t0 n

theorem norm_eval_le {N : ℕ} {h : ℂ[X]} (hh : Size N (exp (-N)) h) (x : ℂ) : ‖h.eval x‖ ≤ (‖x‖ + 1) ^ N := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hh.1)]
  refine (norm_sum_le_of_le _ fun k _ => ?_).trans (geom_le (norm_nonneg x) N)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) ((hh.2 k).trans (by simp))

theorem const_le (M : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ c : ℝ, M * exp (c * N) ≤ exp ((c + 1) * N) :=
  ((tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M).mono fun N h c => by
    rw [add_mul, exp_add, one_mul, mul_comm]; gcongr; exact h

theorem exists_pow_le {K : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn f K) : ∃ Q : ℝ, ∀ x ∈ K, ∀ N : ℕ, ∀ n ≤ N, ‖f x ^ n‖ ≤ exp (Q * N) := by
  obtain ⟨Q, hQ⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨Q, fun x hx N n hn => ?_⟩
  rw [norm_pow, mul_comm, exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith [hQ x hx, add_one_le_exp Q]) n).trans
    (pow_le_pow_right₀ (one_le_exp ((norm_nonneg _).trans (hQ x hx))) hn)

theorem norm_mul_le_exp {y z : ℂ} {c d N : ℝ} (hy : ‖y‖ ≤ exp (c * N)) (hz : ‖z‖ ≤ exp (d * N)) : ‖y * z‖ ≤ exp ((c + d) * N) := by
  rw [add_mul, exp_add]
  exact norm_mul_le_of_le hy hz

theorem close_zero {q : ℂ[X]} (hR : 0 < R) (hq : ∀ x ∈ closedBall 0 R, q.eval x ≠ 0) (w : ℕ) (L : ℝ) :
    ∀ᶠ c : ℝ in atBot, ∀ N : ℕ, ∀ n ≤ N, ∀ (p : ℂ[X]) (f : ℂ → ℂ), AnalyticOnNhd ℂ f (closedBall 0 R) →
      (∀ x ∈ closedBall 0 R, ‖q.eval x ^ n * p.eval x - f x‖ ≤ exp (c * N)) →
      Close (exp (-L * N)) (w * N) p (((q : ℂ⟦X⟧) ^ n)⁻¹ * seriesAt f 0) := by
  obtain ⟨Q, hQ⟩ := exists_pow_le (f := fun x => (q.eval x)⁻¹) (isCompact_closedBall 0 R) (q.continuousOn.inv₀ hq)
  filter_upwards [eventually_le_atBot (-L - Q - w * |log R|)] with c hc N n hn p f hf le k hk
  have z := mem_closedBall_self (x := (0 : ℂ)) hR.le
  have hg : AnalyticOnNhd ℂ (fun x => (q.eval x)⁻¹ ^ n) (closedBall 0 R) := fun x hx => ((analytic_eval q x).inv (hq x hx)).pow n
  have inv : ((q : ℂ⟦X⟧) ^ n)⁻¹ = seriesAt (fun x => (q.eval x)⁻¹ ^ n) 0 := by
    have : (fun x => (q.eval x)⁻¹ ^ n * (q ^ n).eval x) =ᶠ[𝓝 0] fun x => (1 : ℂ[X]).eval x := by
      filter_upwards [closedBall_mem_nhds 0 hR] with x hx using by simp [hq x hx]
    have e : seriesAt (fun x => (q.eval x)⁻¹ ^ n * (q ^ n).eval x) 0 = seriesAt (fun x => (1 : ℂ[X]).eval x) 0 := by
      simp only [seriesAt, this.iteratedDeriv_eq]
    rw [seriesAt_mul (hg 0 z) (analytic_eval _ _), seriesAt_eval, seriesAt_eval] at e
    exact (PowerSeries.inv_eq_iff_mul_eq_one (by simp [coeff_zero_eq_eval_zero, hq 0 z])).2 (by simpa using e)
  have := norm_coeff_le (f := fun x => p.eval x - (q.eval x)⁻¹ ^ n * f x) (M := exp ((Q + c) * N)) hR
    (fun x hx => (analytic_eval p x).sub ((hg x hx).mul (hf x hx)))
    (fun x hx => by simpa [mul_sub, hq x hx, -norm_mul, -Complex.norm_mul] using norm_mul_le_exp (hQ x hx N n hn) (le x hx)) k
  rw [seriesAt_sub (analytic_eval _ _) ((hg 0 z).fun_mul (hf 0 z)), seriesAt_mul (hg 0 z) (hf 0 z), ← inv, seriesAt_eval, taylor_zero, map_sub] at this
  refine this.trans ?_
  rw [← exp_log hR, ← exp_nat_mul, ← exp_sub, exp_le_exp]
  have hk : (k : ℝ) ≤ w * N := by exact_mod_cast hk.le
  nlinarith [neg_abs_le (log R), abs_nonneg (log R), k.cast_nonneg (α := ℝ), N.cast_nonneg (α := ℝ)]

theorem exists_radius (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) (c L : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 8 ∧ ∀ N n : ℕ, δ * N ≤ n → ∀ (a : ℂ) (f : ℂ → ℂ), AnalyticOnNhd ℂ f (closedBall a (t * R)) →
      (∀ x ∈ closedBall a (t * R), ‖f x‖ ≤ exp ((c + log t) * N)) → Close (exp (-L * N)) (N - n) (seriesAt f a) 0 := by
  obtain ⟨s, s0, small, hs⟩ := ((eventually_le_atBot 0).and ((tendsto_exp_atBot.eventually_le_const (u := 1 / 8) (by norm_num)).and
    (eventually_le_atBot ((-L - c - |log R|) / δ)))).exists
  refine ⟨exp s, exp_pos s, small, fun N n hn a f hf le k hk => ?_⟩
  rw [map_zero, sub_zero]
  refine (norm_coeff_le (by positivity) hf le k).trans ?_
  rw [← exp_log hR, ← exp_add, ← exp_nat_mul, ← exp_sub, exp_le_exp, log_exp]
  have hk : (k : ℝ) + n ≤ N := by exact_mod_cast (by omega : k + n ≤ N)
  rw [le_div_iff₀ hδ] at hs
  nlinarith [neg_abs_le (log R), abs_nonneg (log R), k.cast_nonneg (α := ℝ), N.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]

end PCurvatureTheory.Conjugate.Boxes
