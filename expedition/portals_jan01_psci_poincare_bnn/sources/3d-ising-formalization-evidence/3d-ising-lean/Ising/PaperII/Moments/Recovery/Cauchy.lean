import Ising.Shared.Analysis.PowerSeries.LeibnizComplex

/-!
# Stage ExAF: Cauchy estimates for quotients of polynomials, maximum modulus, limits

Complex-analytic tools for the height bounds of the appendix "Moment polynomials, height bounds
and the global product" of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 3918-3942):
"Cauchy's estimate bounds each coefficient", "by the maximum modulus principle for the
polynomial", "Cauchy's estimate and stabilization".

* `exAF_cauchy_quot`: if `φ ∈ ℂ⟦X⟧` is the formal quotient `H/P` of two polynomials
  (`φ · P = H`), `P` has no zero in the closed disc `|z| ≤ r` and `|H| ≤ C |P|` on the circle
  `|z| = r`, then `|[X^k] φ| ≤ C / r^k` (Cauchy's estimate for the holomorphic function `H/P`,
  whose Taylor coefficients are the coefficients of `φ`);
* `exAF_cauchy_poly`, `exAF_cauchy_int`: the special case of a polynomial, and of an integer
  polynomial evaluated at complex points;
* `exAF_maxmod_poly`: a polynomial bounded by `C` on the unit circle is bounded by `C` on the
  closed unit disc;
* `exAF_tendsto_aeval`: if real polynomials of degree at most `D` converge pointwise on an
  infinite set of reals to a polynomial of degree at most `D`, then their values converge at
  every complex point (Lagrange interpolation).

Everything here is generic.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

open Polynomial in
/-- The Taylor coefficients at `0` of the holomorphic quotient `H/P` of two complex polynomials
with `P(0) ≠ 0` satisfy the Cauchy product relation `Σ_{i+j=n} a_i P_j = H_n`. -/
theorem exAF_cau_taylor_mul (P H : ℂ[X]) (hP0 : P.eval 0 ≠ 0) (n : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      iteratedDeriv ij.1 (fun z ↦ H.eval z / P.eval z) 0 / (ij.1.factorial : ℂ) * P.coeff ij.2 =
      H.coeff n := by
  set f : ℂ → ℂ := fun z ↦ H.eval z / P.eval z with hf
  have hcont : ContinuousAt (fun z : ℂ ↦ P.eval z) 0 := P.continuous.continuousAt
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), P.eval z ≠ 0 := hcont.eventually_ne hP0
  have hfan : AnalyticAt ℂ f 0 :=
    ((AnalyticOnNhd.eval_polynomial H) 0 (Set.mem_univ _)).div
      ((AnalyticOnNhd.eval_polynomial P) 0 (Set.mem_univ _)) hP0
  have heq : (fun x ↦ P.eval x * iteratedDeriv 0 f x) =ᶠ[𝓝 0] fun x ↦ H.eval x := by
    filter_upwards [hne] with z hz
    rw [iteratedDeriv_zero, hf]
    field_simp
  have h1 := iteratedDeriv_eval_mul_iteratedDeriv_complex P f 0 n 0 hfan
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_polynomial_eval_complex] at h1
  beta_reduce at h1
  have hc : ∀ (Q : ℂ[X]) (k : ℕ), ((derivative^[k]) Q).eval 0 = (k.factorial : ℂ) * Q.coeff k := by
    intro Q k
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul]
  simp only [hc] at h1
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h2 : (n.factorial : ℂ) * ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 / (k.factorial : ℂ) * P.coeff (n - k) = n.factorial * H.coeff n := by
    rw [h1, Finset.mul_sum, ← Finset.sum_flip (f := fun k ↦ (n.choose k : ℂ) *
      ((k.factorial : ℂ) * P.coeff k) * iteratedDeriv (n - k + 0) f 0)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hkf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hch : (n.choose (n - k) : ℂ) * ((n - k).factorial : ℂ) * (k.factorial : ℂ) =
        n.factorial := by
      have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n k)
      rw [Nat.sub_sub_self hk'] at h3
      exact_mod_cast h3
    rw [add_zero, Nat.sub_sub_self hk', ← hch]
    field_simp
  exact mul_left_cancel₀ hn h2

open Polynomial in
/-- **Cauchy's estimate for a quotient of polynomials.** Let `φ ∈ ℂ⟦X⟧` satisfy `φ · P = H` for
complex polynomials `P`, `H`, let `P` have no zero in the closed disc `|z| ≤ r` (`r > 0`), and
let `|H(z)| ≤ C |P(z)|` on the circle `|z| = r`. Then `|[X^k] φ| ≤ C / r^k` for every `k`. -/
theorem exAF_cauchy_quot (P H : ℂ[X]) (φ : PowerSeries ℂ)
    (hφ : φ * (P : PowerSeries ℂ) = (H : PowerSeries ℂ)) (r C : ℝ) (hr : 0 < r)
    (hP : ∀ z : ℂ, ‖z‖ ≤ r → P.eval z ≠ 0)
    (hC : ∀ z : ℂ, ‖z‖ = r → ‖H.eval z‖ ≤ C * ‖P.eval z‖) (k : ℕ) :
    ‖PowerSeries.coeff k φ‖ ≤ C / r ^ k := by
  set f : ℂ → ℂ := fun z ↦ H.eval z / P.eval z with hf
  have hP0 : P.eval 0 ≠ 0 := hP 0 (by simpa using hr.le)
  -- the Taylor series of `f` is `φ`
  set a : PowerSeries ℂ := PowerSeries.mk fun i ↦ iteratedDeriv i f 0 / (i.factorial : ℂ)
    with ha
  have haP : a * (P : PowerSeries ℂ) = (H : PowerSeries ℂ) := by
    ext n
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, ← exAF_cau_taylor_mul P H hP0 n]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [ha, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  have hPne : (P : PowerSeries ℂ) ≠ 0 := by
    intro h
    apply hP0
    have h0 : P = 0 := by exact_mod_cast h
    simp [h0]
  have haφ : a = φ := mul_right_cancel₀ hPne (haP.trans hφ.symm)
  -- Cauchy's estimate
  have hdiff : DifferentiableOn ℂ f (closure (Metric.ball (0 : ℂ) r)) := by
    rw [closure_ball _ hr.ne']
    intro z hz
    have hz' : ‖z‖ ≤ r := by simpa using hz
    exact (H.differentiableAt.div P.differentiableAt (hP z hz')).differentiableWithinAt
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ C := by
    intro z hz
    have hz' : ‖z‖ = r := by simpa using hz
    have hpos : 0 < ‖P.eval z‖ := norm_pos_iff.2 (hP z hz'.le)
    rw [hf, norm_div, div_le_iff₀ hpos]
    exact hC z hz'
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
    hdiff.diffContOnCl hbound
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [← haφ, ha, PowerSeries.coeff_mk, norm_div, Complex.norm_natCast, div_le_iff₀ hkf]
  calc ‖iteratedDeriv k f 0‖ ≤ k.factorial * C / r ^ k := hcau
    _ = C / r ^ k * k.factorial := by ring

open Polynomial in
/-- **Cauchy's estimate for a polynomial:** if `|P(z)| ≤ C` on the circle `|z| = r`, `r > 0`,
then `|[X^k] P| ≤ C / r^k`. -/
theorem exAF_cauchy_poly (P : ℂ[X]) (r C : ℝ) (hr : 0 < r)
    (hC : ∀ z : ℂ, ‖z‖ = r → ‖P.eval z‖ ≤ C) (k : ℕ) : ‖P.coeff k‖ ≤ C / r ^ k := by
  have h := exAF_cauchy_quot 1 P (P : PowerSeries ℂ) (by simp) r C hr (fun z _ ↦ by simp)
    (fun z hz ↦ by simpa using hC z hz) k
  rwa [Polynomial.coeff_coe] at h

open Polynomial in
/-- **Cauchy's estimate for an integer polynomial:** if `|P(y)| ≤ C` for all complex `y` on the
circle `|y| = r`, `r > 0`, then `|[y^k] P| ≤ C / r^k`. -/
theorem exAF_cauchy_int (P : ℤ[X]) (r C : ℝ) (hr : 0 < r)
    (hC : ∀ y : ℂ, ‖y‖ = r → ‖aeval y P‖ ≤ C) (k : ℕ) : |((P.coeff k : ℤ) : ℝ)| ≤ C / r ^ k := by
  have h := exAF_cauchy_poly (P.map (Int.castRingHom ℂ)) r C hr (fun z hz ↦ by
    have h1 := hC z hz
    rw [aeval_def, algebraMap_int_eq] at h1
    rwa [eval_map]) k
  rw [coeff_map, eq_intCast] at h
  have h2 : ‖((P.coeff k : ℤ) : ℂ)‖ = |((P.coeff k : ℤ) : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rwa [h2] at h

open Polynomial in
/-- **Maximum modulus for a polynomial on the unit disc:** if `|P(z)| ≤ C` on the unit circle,
then `|P(z)| ≤ C` for all `|z| ≤ 1`. -/
theorem exAF_maxmod_poly (P : ℂ[X]) (C : ℝ) (hC : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ C) (z : ℂ)
    (hz : ‖z‖ ≤ 1) : ‖P.eval z‖ ≤ C := by
  have hd : DiffContOnCl ℂ (fun w : ℂ ↦ P.eval w) (Metric.ball (0 : ℂ) 1) :=
    P.differentiable.diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd ?_ ?_
  · intro w hw
    rw [frontier_ball _ one_ne_zero] at hw
    exact hC w (by simpa using hw)
  · rw [closure_ball _ one_ne_zero]
    simpa using hz

open Polynomial in
/-- **Limits of polynomials of bounded degree.** If real polynomials `p_i` of degree at most `D`
converge, at every point of an infinite set `S ⊆ ℝ`, to the values of a real polynomial `p` of
degree at most `D`, then `p_i(z) → p(z)` at every complex `z` (the values at `D + 1` nodes
determine the polynomial linearly, by Lagrange interpolation). -/
theorem exAF_tendsto_aeval {ι : Type*} (l : Filter ι) (D : ℕ) (pk : ι → ℝ[X]) (p : ℝ[X])
    (S : Set ℝ) (hS : S.Infinite) (hdeg : ∀ i, (pk i).natDegree ≤ D) (hp : p.natDegree ≤ D)
    (hlim : ∀ x ∈ S, Tendsto (fun i ↦ (pk i).eval x) l (𝓝 (p.eval x))) (z : ℂ) :
    Tendsto (fun i ↦ aeval z (pk i)) l (𝓝 (aeval z p)) := by
  obtain ⟨T, hTS, hTcard⟩ := hS.exists_subset_card_eq (D + 1)
  have key : ∀ q : ℝ[X], q.natDegree ≤ D →
      aeval z q = ∑ x ∈ T, ((q.eval x : ℝ) : ℂ) * aeval z (Lagrange.basis T id x) := by
    intro q hq
    have hlt : q.degree < T.card := by
      rw [hTcard]
      exact lt_of_le_of_lt (degree_le_of_natDegree_le hq) (by exact_mod_cast Nat.lt_succ_self D)
    have h := Lagrange.eq_interpolate (v := id) (Set.injOn_id _) hlt
    conv_lhs => rw [h]
    simp [Lagrange.interpolate_apply, map_sum]
  simp only [key _ (hdeg _), key p hp]
  exact tendsto_finsetSum _ fun x hx ↦
    ((Complex.continuous_ofReal.tendsto _).comp (hlim x (hTS hx))).mul_const _

end Ising3D
