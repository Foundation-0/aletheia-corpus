import PCurvature.DifferentialEquations.Charts
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section
namespace PCurvatureTheory.Germ
open Polynomial Metric Filter Topology
open scoped PowerSeries Nat

section
variable {R α : Type*} [NormedRing R] [NormedAlgebra ℂ R] {f g : ℂ → R}

theorem coeff_series (f : ℂ → R) (n) : PowerSeries.coeff n (series f) = (n ! : ℂ)⁻¹ • iteratedDeriv n f 0 := PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_series (f : ℂ → R) : PowerSeries.constantCoeff (series f) = f 0 := by simp [series]

theorem series_congr (h : f =ᶠ[𝓝 0] g) : series f = series g := by simp only [series, h.iteratedDeriv_eq]

@[simp] theorem series_const (c : R) : series (fun _ => c) = PowerSeries.C c := by
  ext (_ | n) <;> simp [coeff_series, iteratedDeriv_const]

theorem series_smul (c : ℂ) (f : ℂ → R) : series (c • f ·) = c • series f := by
  ext n; rw [PowerSeries.coeff_smul, coeff_series, coeff_series, iteratedDeriv_fun_const_smul_field, smul_comm]

theorem series_const_mul (c : ℂ) (f : ℂ → ℂ) : series (c * f ·) = c • series f := series_smul c f

theorem series_neg (f : ℂ → R) : series (-f ·) = -series f := by simpa using series_smul (-1) f

variable [CompleteSpace R]

theorem series_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) : series (fun z => f z + g z) = series f + series g := by
  ext n; simp [coeff_series, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt]

theorem series_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) : series (fun z => f z - g z) = series f - series g := by
  simp only [sub_eq_add_neg, series_add hf hg.fun_neg, series_neg]

theorem series_sum {s : Finset α} {f : α → ℂ → R} (h : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) : series (∑ a ∈ s, f a ·) = ∑ a ∈ s, series (f a) := by
  ext n; simp [coeff_series, iteratedDeriv_fun_sum fun a m => (h a m).contDiffAt, Finset.smul_sum]

theorem series_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) : series (fun z => f z * g z) = series f * series g := by
  ext n
  rw [coeff_series, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_series, coeff_series, smul_mul_smul_comm, mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Nat.cast_choose ℂ (Finset.mem_range_succ_iff.1 hi), div_eq_mul_inv, inv_mul_cancel_left₀ (mod_cast n.factorial_ne_zero), mul_inv]

theorem series_pow (hf : AnalyticAt ℂ f 0) (n : ℕ) : series (f · ^ n) = series f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, series_mul (hf.fun_pow n) hf, ih]

theorem hasSum_series {r : ℝ} (hf : DifferentiableOn ℂ f (ball 0 r)) {z : ℂ} (hz : z ∈ ball 0 r) :
    HasSum (fun n => z ^ n • PowerSeries.coeff n (series f)) (f z) := by
  simpa only [coeff_series, sub_zero, smul_comm (z ^ _)] using Complex.hasSum_taylorSeries_on_ball hf hz

theorem series_inj (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) : series f = series g ↔ f =ᶠ[𝓝 0] g := by
  refine ⟨fun e => ?_, series_congr⟩
  obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  filter_upwards [ball_mem_nhds 0 hr] with z hz
  exact (hasSum_series (fun z m => (h z m).1.differentiableWithinAt) hz).unique (e ▸ hasSum_series (fun z m => (h z m).2.differentiableWithinAt) hz)

theorem cauchy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {f : ℂ → V} {a : ℂ} {r c : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball a r)) (h : ∀ z ∈ ball a r, ‖f z‖ ≤ c) (n) : ‖(n ! : ℂ)⁻¹ • iteratedDeriv n f a‖ ≤ c / r ^ n := by
  have : ContinuousAt (c / · ^ n) r := by fun_prop (disch := positivity)
  refine ge_of_tendsto (x := 𝓝[<] r) this.continuousWithinAt ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity), ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n ht.1 (hf.diffContOnCl_ball (closedBall_subset_ball ht.2))
    fun z m => h z (sphere_subset_ball ht.2 m)

theorem norm_coeff_series_le {r c : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r)) (h : ∀ z ∈ ball 0 r, ‖f z‖ ≤ c) (n) :
    ‖PowerSeries.coeff n (series f)‖ ≤ c / r ^ n := coeff_series f n ▸ cauchy hr hf h n

theorem series_matrix_mul {ι κ μ : Type*} [Fintype κ] {A : ℂ → Matrix ι κ R} {B : ℂ → Matrix κ μ R}
    (hA : ∀ a b, AnalyticAt ℂ (A · a b) 0) (hB : ∀ a b, AnalyticAt ℂ (B · a b) 0) (a b) :
    series (fun z => (A z * B z) a b) = ∑ c, series (A · a c) * series (B · c b) :=
  (series_sum fun c _ => (hA a c).fun_mul (hB c b)).trans (Finset.sum_congr rfl fun c _ => series_mul (hA a c) (hB c b))

end

theorem series_deriv {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] (f : ℂ → R) : series (deriv f) = PowerSeries.derivative (series f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_series, coeff_series, iteratedDeriv_succ', ← Nat.cast_succ, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 n.succ_ne_zero)]

@[simp] theorem series_id_pow (n : ℕ) : series (fun z : ℂ => z ^ n) = PowerSeries.X ^ n := by
  ext m
  rw [coeff_series, iteratedDeriv_fun_pow_zero, PowerSeries.coeff_X_pow]
  split_ifs with h <;> simp [h, Nat.factorial_ne_zero]

@[simp] theorem series_id : series (fun z : ℂ => z) = PowerSeries.X := by simpa only [pow_one] using series_id_pow 1

theorem series_eval (p : ℂ[X]) : series (p.eval ·) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add, series_add (p.differentiable.analyticAt 0) (q.differentiable.analyticAt 0), hp, hq, coe_add]
  | monomial n c => simp [← C_mul_X_pow_eq_monomial, series_const_mul, PowerSeries.smul_eq_C_mul]

def hasse (j : ℕ) : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧ where
  toFun y := .mk fun n => (n + j).choose j * PowerSeries.coeff (n + j) y
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem hasse_series (j : ℕ) (f : ℂ → ℂ) : hasse j (series f) = series fun z => (j ! : ℂ)⁻¹ * iteratedDeriv j f z := by
  ext n
  have (m : ℕ) : (m ! : ℂ) ≠ 0 := mod_cast m.factorial_ne_zero
  simp only [series_const_mul, PowerSeries.coeff_smul, hasse, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, coeff_series, smul_eq_mul,
    iteratedDeriv_eq_iterate, Function.iterate_add_apply, Nat.cast_choose ℂ (j.le_add_left n), Nat.add_sub_cancel]
  field_simp [this]

end PCurvatureTheory.Germ
