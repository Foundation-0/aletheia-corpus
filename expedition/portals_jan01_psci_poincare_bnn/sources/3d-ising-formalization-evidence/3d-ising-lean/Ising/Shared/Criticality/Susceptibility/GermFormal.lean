import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.DifferentialEquations.Linear.ODEOfFormal

/-!
# From a differential equation on `(0, δ)` to a formal differential equation for the germ

Let `g : ℝ → ℝ` have the power series `Σ s_n vⁿ` at `0`, and let `a : ℕ →₀ ℂ[X]` be a
differential operator with complex polynomial coefficients such that
`Σ_i a_i(v) g^{(i)}(v) = 0` for all `v ∈ (0, δ)`. Then the formal power series `Σ s_n Xⁿ ∈ ℂ⟦X⟧`
is annihilated by the same operator `a` (`suscGerm_formal_of_ode`). This is the converse of
`ode_of_formal_annihilator`.

The proof splits the coefficients of `a` into real and imaginary parts: the two real-analytic
functions `Σ_i (Re a_i)(v) g^{(i)}(v)` and `Σ_i (Im a_i)(v) g^{(i)}(v)` vanish on `(0, δ)`, hence
near `0` (isolated zeros), hence all their derivatives at `0` vanish; by the Leibniz rule these
derivatives are the coefficients of the formal expression.
-/

open scoped Polynomial Topology

open Filter

namespace Ising3D

/-- The polynomial whose coefficients are the real parts of the coefficients of `c`. -/
noncomputable def suscGermRePoly (c : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (c.natDegree + 1), Polynomial.monomial k (c.coeff k).re

/-- The polynomial whose coefficients are the imaginary parts of the coefficients of `c`. -/
noncomputable def suscGermImPoly (c : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (c.natDegree + 1), Polynomial.monomial k (c.coeff k).im

/-- The coefficients of `suscGermRePoly c` are the real parts of the coefficients of `c`. -/
theorem suscGerm_rePoly_coeff (c : ℂ[X]) (k : ℕ) :
    (suscGermRePoly c).coeff k = (c.coeff k).re := by
  rw [suscGermRePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.range (c.natDegree + 1)) k]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using h), Complex.zero_re]

/-- The coefficients of `suscGermImPoly c` are the imaginary parts of the coefficients of
`c`. -/
theorem suscGerm_imPoly_coeff (c : ℂ[X]) (k : ℕ) :
    (suscGermImPoly c).coeff k = (c.coeff k).im := by
  rw [suscGermImPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.range (c.natDegree + 1)) k]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using h), Complex.zero_im]

/-- At a real point, the real part of the value of `c` is the value of `suscGermRePoly c`. -/
theorem suscGerm_rePoly_eval (c : ℂ[X]) (v : ℝ) :
    (suscGermRePoly c).eval v = (c.eval (v : ℂ)).re := by
  rw [Polynomial.eval_eq_sum_range (p := c), Complex.re_sum, suscGermRePoly,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_monomial, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- At a real point, the imaginary part of the value of `c` is the value of
`suscGermImPoly c`. -/
theorem suscGerm_imPoly_eval (c : ℂ[X]) (v : ℝ) :
    (suscGermImPoly c).eval v = (c.eval (v : ℂ)).im := by
  rw [Polynomial.eval_eq_sum_range (p := c), Complex.im_sum, suscGermImPoly,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_monomial, ← Complex.ofReal_pow, Complex.im_mul_ofReal]

/-- **Real form.** If `g` has the power series `Σ s_n vⁿ` at `0` and satisfies the differential
equation `Σ_{i ∈ T} b_i(v) g^{(i)}(v) = 0` with real polynomial coefficients on `(0, δ)`, then
the coefficients `s` satisfy the corresponding formal relation: for every `n`,
`Σ_{i ∈ T} Σ_{k ≤ n} (b_i)_k (n - k + 1)^{(i)} s_{n - k + i} = 0`. -/
theorem suscGerm_coeff_relation_of_ode (g : ℝ → ℝ) (s : ℕ → ℝ)
    (hgerm : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ s) 0)
    (b : ℕ → ℝ[X]) (T : Finset ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hode : ∀ v ∈ Set.Ioo 0 δ, ∑ i ∈ T, (b i).eval v * iteratedDeriv i g v = 0) (n : ℕ) :
    ∑ i ∈ T, ∑ k ∈ Finset.range (n + 1),
      (b i).coeff k * ((n - k + 1).ascFactorial i * s (n - k + i)) = 0 := by
  have hg0 : AnalyticAt ℝ g 0 := hgerm.analyticAt
  have hgi : ∀ i, AnalyticAt ℝ (iteratedDeriv i g) 0 := fun i ↦ by
    rw [iteratedDeriv_eq_iterate]
    exact hg0.iterated_deriv i
  have hterm : ∀ i, AnalyticAt ℝ (fun x ↦ (b i).eval x * iteratedDeriv i g x) 0 :=
    fun i ↦ ((AnalyticOnNhd.eval_polynomial (b i)) 0 (Set.mem_univ _)).mul (hgi i)
  have hFan : AnalyticAt ℝ (fun x ↦ ∑ i ∈ T, (b i).eval x * iteratedDeriv i g x) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ hterm i
  -- the function vanishes near `0`
  have hzero : (fun x ↦ ∑ i ∈ T, (b i).eval x * iteratedDeriv i g x) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    rcases hFan.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ),
          ∑ i ∈ T, (b i).eval x * iteratedDeriv i g x ≠ 0 :=
        h.filter_mono (nhdsWithin_mono _ fun x hx ↦ ne_of_gt hx)
      have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 δ := Ioo_mem_nhdsGT hδ
      obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
      exact hx1 (hode x hx2)
  have hderiv := hzero.iteratedDeriv_eq n
  have hcont : ∀ i ∈ T, ContDiffAt ℝ n (fun x ↦ (b i).eval x * iteratedDeriv i g x) 0 :=
    fun i _ ↦ (hterm i).contDiffAt
  have key : ∀ i ∈ T, iteratedDeriv n (fun x ↦ (b i).eval x * iteratedDeriv i g x) 0 =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (b i).coeff k * ((n - k + 1).ascFactorial i * s (n - k + i)) := by
    intro i _
    rw [iteratedDeriv_eval_mul_iteratedDeriv _ _ _ _ _ hg0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e1 : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    rw [iteratedDeriv_zero_eq_of_hasFPowerSeriesAt g _ hgerm,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, ← Nat.factorial_mul_ascFactorial (n - k) i]
    push_cast
    linear_combination ((b i).coeff k * ((n - k + 1).ascFactorial i : ℝ) * s (n - k + i)) * e1
  rw [iteratedDeriv_fun_sum hcont, Finset.sum_congr rfl key, ← Finset.mul_sum] at hderiv
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h0 : iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by
    simp
  rw [h0] at hderiv
  exact (mul_eq_zero.1 hderiv).resolve_left hn

/-- The `n`-th coefficient of `c · Dⁱ G` for a complex polynomial `c` and a formal power series
`G ∈ ℂ⟦X⟧`. -/
theorem suscGerm_coeff_smul_iterDeriv (c : ℂ[X]) (G : PowerSeries ℂ) (i n : ℕ) :
    PowerSeries.coeff n (c • iterDeriv i G) =
      ∑ k ∈ Finset.range (n + 1),
        c.coeff k * ((n - k + 1).ascFactorial i * PowerSeries.coeff (n - k + i) G) := by
  rw [iterDeriv, Algebra.smul_def, PowerSeries.algebraMap_apply', PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a _ * PowerSeries.coeff b _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Algebra.algebraMap_self, RingHom.id_apply]
  exact congrArg _ (PowerSeries.coeff_iterate_derivative G i (n - k))

/-- **From the differential equation to the formal series.** If `g : ℝ → ℝ` has the power
series `Σ s_n vⁿ` at `0` and satisfies `Σ_i a_i(v) g^{(i)}(v) = 0` on `(0, δ)` for an operator
`a` with complex polynomial coefficients, then `a` annihilates the formal series
`Σ s_n Xⁿ ∈ ℂ⟦X⟧`. -/
theorem suscGerm_formal_of_ode (g : ℝ → ℝ) (s : ℕ → ℝ)
    (hgerm : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ s) 0)
    (a : ℕ →₀ ℂ[X]) (δ : ℝ) (hδ : 0 < δ)
    (hode : ∀ v ∈ Set.Ioo 0 δ,
      (a.sum fun i c ↦ c.eval (v : ℂ) * ((iteratedDeriv i g v : ℝ) : ℂ)) = 0) :
    (a.sum fun i c ↦ c • iterDeriv i (PowerSeries.mk fun n ↦ (s n : ℂ))) = 0 := by
  have hre := suscGerm_coeff_relation_of_ode g s hgerm (fun i ↦ suscGermRePoly (a i)) a.support
    δ hδ (fun v hv ↦ by
      have h := congrArg Complex.re (hode v hv)
      rw [Finsupp.sum, Complex.re_sum, Complex.zero_re] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.re_mul_ofReal, suscGerm_rePoly_eval])
  have him := suscGerm_coeff_relation_of_ode g s hgerm (fun i ↦ suscGermImPoly (a i)) a.support
    δ hδ (fun v hv ↦ by
      have h := congrArg Complex.im (hode v hv)
      rw [Finsupp.sum, Complex.im_sum, Complex.zero_im] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.im_mul_ofReal, suscGerm_imPoly_eval])
  ext n
  simp only [Finsupp.sum, map_sum, map_zero, suscGerm_coeff_smul_iterDeriv, PowerSeries.coeff_mk]
  have hcast : ∀ i k : ℕ, (a i).coeff k * (((n - k + 1).ascFactorial i : ℂ) * (s (n - k + i) : ℂ))
      = (a i).coeff k * (((((n - k + 1).ascFactorial i : ℝ) * s (n - k + i) : ℝ)) : ℂ) := by
    intro i k
    push_cast
    ring
  simp only [hcast]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.zero_re, ← hre n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.re_mul_ofReal, suscGerm_rePoly_coeff]
  · rw [Complex.im_sum, Complex.zero_im, ← him n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.im_mul_ofReal, suscGerm_imPoly_coeff]

end Ising3D
