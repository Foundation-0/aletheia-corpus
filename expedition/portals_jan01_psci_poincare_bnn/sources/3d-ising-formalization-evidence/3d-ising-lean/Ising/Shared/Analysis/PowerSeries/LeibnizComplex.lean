import Ising.Shared.Foundations.Prelude

/-!
# Leibniz rule for a polynomial times an iterated derivative, over `ℂ`
-/

open scoped Polynomial

namespace Ising3D

/-- The iterated derivative of a complex polynomial function is the evaluation of the iterated
formal derivative. -/
theorem iteratedDeriv_polynomial_eval_complex (a : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun x : ℂ ↦ a.eval x) = fun x ↦ ((Polynomial.derivative^[k]) a).eval x := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun x : ℂ ↦ a.eval x) = fun x ↦ a.derivative.eval x from
      funext fun x ↦ Polynomial.deriv a, ih, Function.iterate_succ_apply]

/-- Iterated derivatives of a complex function compose additively:
`(f^{(i)})^{(m)} = f^{(m + i)}`. -/
theorem iteratedDeriv_iteratedDeriv_complex (f : ℂ → ℂ) (m i : ℕ) :
    iteratedDeriv m (iteratedDeriv i f) = iteratedDeriv (m + i) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- Leibniz rule: the `n`-th derivative of `a(x) · g^{(i)}(x)` for a complex polynomial `a` and a
function `g` holomorphic near `z`. -/
theorem iteratedDeriv_eval_mul_iteratedDeriv_complex (a : ℂ[X]) (g : ℂ → ℂ) (i n : ℕ) (z : ℂ)
    (hg : AnalyticAt ℂ g z) :
    iteratedDeriv n (fun x ↦ a.eval x * iteratedDeriv i g x) z =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((Polynomial.derivative^[k]) a).eval z *
        iteratedDeriv (n - k + i) g z := by
  have h1 : ContDiffAt ℂ n (fun x : ℂ ↦ a.eval x) z :=
    ((AnalyticOnNhd.eval_polynomial a) z (Set.mem_univ z)).contDiffAt
  have h2 : ContDiffAt ℂ n (iteratedDeriv i g) z := by
    rw [iteratedDeriv_eq_iterate]
    exact (hg.iterated_deriv i).contDiffAt
  rw [iteratedDeriv_fun_mul h1 h2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_polynomial_eval_complex, iteratedDeriv_iteratedDeriv_complex]

end Ising3D
