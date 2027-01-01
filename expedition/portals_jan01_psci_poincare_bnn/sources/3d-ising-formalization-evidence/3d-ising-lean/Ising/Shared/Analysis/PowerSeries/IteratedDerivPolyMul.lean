import Ising.Shared.Foundations.Prelude

/-!
# Leibniz rule for a polynomial times an iterated derivative
-/

open scoped Polynomial

namespace Ising3D

/-- The iterated derivative of a real polynomial function is the evaluation of the iterated
formal derivative. -/
theorem iteratedDeriv_polynomial_eval (a : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ a.eval x) = fun x ↦ ((Polynomial.derivative^[k]) a).eval x := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun x : ℝ ↦ a.eval x) = fun x ↦ a.derivative.eval x from
      funext fun x ↦ Polynomial.deriv a, ih, Function.iterate_succ_apply]

/-- Iterated derivatives compose additively: `(f^{(i)})^{(m)} = f^{(m + i)}`. -/
theorem iteratedDeriv_iteratedDeriv (f : ℝ → ℝ) (m i : ℕ) :
    iteratedDeriv m (iteratedDeriv i f) = iteratedDeriv (m + i) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- Leibniz rule: the `n`-th derivative of `a(x) · g^{(i)}(x)` for a polynomial `a` and a function
`g` analytic at `t`. -/
theorem iteratedDeriv_eval_mul_iteratedDeriv (a : ℝ[X]) (g : ℝ → ℝ) (i n : ℕ) (t : ℝ)
    (hg : AnalyticAt ℝ g t) :
    iteratedDeriv n (fun x ↦ a.eval x * iteratedDeriv i g x) t =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((Polynomial.derivative^[k]) a).eval t *
        iteratedDeriv (n - k + i) g t := by
  have h1 : ContDiffAt ℝ n (fun x : ℝ ↦ a.eval x) t :=
    ((AnalyticOnNhd.eval_polynomial a) t (Set.mem_univ t)).contDiffAt
  have h2 : ContDiffAt ℝ n (iteratedDeriv i g) t := by
    rw [iteratedDeriv_eq_iterate]
    exact (hg.iterated_deriv i).contDiffAt
  rw [iteratedDeriv_fun_mul h1 h2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_polynomial_eval, iteratedDeriv_iteratedDeriv]

end Ising3D
