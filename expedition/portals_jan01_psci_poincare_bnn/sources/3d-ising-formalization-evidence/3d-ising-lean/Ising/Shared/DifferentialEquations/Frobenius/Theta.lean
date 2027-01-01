import Ising.Shared.DifferentialEquations.Frobenius.Definitions

/-!
# `θ`-calculus (stage L0 of the local Frobenius theory)

Rules for the iterates of Euler's operator `θ = s d/ds` (`frobTheta`): linearity, Leibniz,
powers `s^λ`, conjugation by `s^λ`, logarithms, and the Stirling conversion
`s^i f^{(i)} = θ (θ - 1) ⋯ (θ - i + 1) f`.

The statements are pointwise, with `AnalyticAt` hypotheses at the point (analyticity at a point
gives analyticity on a neighbourhood, which is what the inductions need); the inductions are
carried out for germs (`=ᶠ[𝓝 s]`).  The rules involving `s^λ` or `log s` require `s > 0`.

All statements of this file are proved.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- **L0.3.** `x ↦ x ^ λ` is analytic at every `s > 0`. -/
theorem frob_analyticAt_rpow_const {s : ℝ} (hs : 0 < s) (lam : ℝ) :
    AnalyticAt ℝ (fun x : ℝ ↦ x ^ lam) s := by
  have h1 : AnalyticAt ℝ (fun x : ℝ ↦ Real.exp (Real.log x * lam)) s :=
    ((analyticAt_log hs).mul analyticAt_const).rexp
  refine h1.congr ?_
  filter_upwards [lt_mem_nhds hs] with x hx
  rw [Real.rpow_def_of_pos hx]

/-- `θ` is additive at a point where both functions are differentiable. -/
theorem frobTheta_add_apply {f g : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f s)
    (hg : DifferentiableAt ℝ g s) :
    frobTheta (fun x ↦ f x + g x) s = frobTheta f s + frobTheta g s := by
  simp only [frobTheta]
  rw [deriv_fun_add hf hg]
  ring

/-- `θ` is a derivation: `θ (f g) = θ f · g + f · θ g` at a point where both functions are
differentiable. -/
theorem frobTheta_mul_apply {f g : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f s)
    (hg : DifferentiableAt ℝ g s) :
    frobTheta (fun x ↦ f x * g x) s = frobTheta f s * g s + f s * frobTheta g s := by
  simp only [frobTheta]
  rw [deriv_fun_mul hf hg]
  ring

/-- `θ` commutes with multiplication by a constant (no regularity needed). -/
theorem frobTheta_const_mul (c : ℝ) (f : ℝ → ℝ) :
    frobTheta (fun x ↦ c * f x) = fun x ↦ c * frobTheta f x := by
  funext s
  simp only [frobTheta, deriv_const_mul_field]
  ring

/-- **L0.9 (scalars).** The iterates of `θ` commute with multiplication by a constant. -/
theorem frobTheta_iterate_const_mul (c : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    frobTheta^[j] (fun x ↦ c * f x) = fun x ↦ c * (frobTheta^[j] f) x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, frobTheta_const_mul,
      Function.iterate_succ_apply']

/-- **L0.9 (sums of two, germs).** The iterates of `θ` are additive, near a point at which
both functions are analytic. -/
theorem frobTheta_iterate_add_eventuallyEq {f g : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s)
    (hg : AnalyticAt ℝ g s) (j : ℕ) :
    frobTheta^[j] (fun x ↦ f x + g x) =ᶠ[𝓝 s]
      fun x ↦ (frobTheta^[j] f) x + (frobTheta^[j] g) x := by
  induction j with
  | zero => exact Filter.EventuallyEq.rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    refine (frobTheta_congr ih).trans ?_
    filter_upwards [(frobTheta_iterate_analyticAt hf j).eventually_analyticAt,
      (frobTheta_iterate_analyticAt hg j).eventually_analyticAt] with x hx1 hx2
    simp only [frobTheta]
    rw [deriv_fun_add hx1.differentiableAt hx2.differentiableAt]
    ring

/-- **L0.9 (sums of two).** The iterates of `θ` are additive on functions analytic at the
point. -/
theorem frobTheta_iterate_add {f g : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s)
    (hg : AnalyticAt ℝ g s) (j : ℕ) :
    (frobTheta^[j] (fun x ↦ f x + g x)) s = (frobTheta^[j] f) s + (frobTheta^[j] g) s :=
  (frobTheta_iterate_add_eventuallyEq hf hg j).eq_of_nhds

/-- **L0.9 (finite sums).** The iterates of `θ` commute with finite sums of functions analytic
at the point. -/
theorem frobTheta_iterate_sum {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ} {s : ℝ}
    (hf : ∀ i ∈ I, AnalyticAt ℝ (f i) s) (j : ℕ) :
    (frobTheta^[j] (fun x ↦ ∑ i ∈ I, f i x)) s = ∑ i ∈ I, (frobTheta^[j] (f i)) s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    cases j with
    | zero => rfl
    | succ j => rw [frobTheta_iterate_succ_const]
  | insert i I hi ih =>
    have h1 : AnalyticAt ℝ (fun x ↦ ∑ k ∈ I, f k x) s :=
      Finset.analyticAt_fun_sum _ fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hi]
    rw [frobTheta_iterate_add (hf i (Finset.mem_insert_self i I)) h1,
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- **L0.5 (Leibniz, germs).** Near a point at which `f` and `g` are analytic,
`θ^l (f g) = Σ_{i + j = l} C(l, i) θ^i f · θ^j g`. -/
theorem frobTheta_iterate_mul_eventuallyEq {f g : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s)
    (hg : AnalyticAt ℝ g s) (l : ℕ) :
    frobTheta^[l] (fun x ↦ f x * g x) =ᶠ[𝓝 s] fun x ↦
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal l,
        (l.choose ij.1 : ℝ) * ((frobTheta^[ij.1] f) x * (frobTheta^[ij.2] g) x) := by
  induction l with
  | zero => exact Filter.Eventually.of_forall fun x ↦ by simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine (frobTheta_congr ih).trans ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hfx hgx
    have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal l, AnalyticAt ℝ (fun y ↦
        (l.choose ij.1 : ℝ) * ((frobTheta^[ij.1] f) y * (frobTheta^[ij.2] g) y)) x :=
      fun ij _ ↦ analyticAt_const.mul
        ((frobTheta_iterate_analyticAt hfx _).mul (frobTheta_iterate_analyticAt hgx _))
    have h1 := frobTheta_iterate_sum (Finset.HasAntidiagonal.antidiagonal l) hterm 1
    simp only [Function.iterate_one] at h1
    rw [h1, Finset.sum_antidiagonal_choose_succ_mul
      (fun i j ↦ (frobTheta^[i] f) x * (frobTheta^[j] g) x) l, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = l := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hsym : l.choose ij.2 = l.choose ij.1 := Nat.choose_symm_of_eq_add (by omega)
    rw [frobTheta_const_mul]
    beta_reduce
    rw [frobTheta_mul_apply (frobTheta_iterate_analyticAt hfx _).differentiableAt
      (frobTheta_iterate_analyticAt hgx _).differentiableAt, hsym]
    simp only [Function.iterate_succ_apply']
    ring

/-- **L0.5 (Leibniz).** For `f`, `g` analytic at `s`:
`θ^l (f g) = Σ_{k ≤ l} C(l, k) θ^k f · θ^{l-k} g` at `s`. -/
theorem frobTheta_iterate_mul {f g : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s)
    (hg : AnalyticAt ℝ g s) (l : ℕ) :
    (frobTheta^[l] (fun x ↦ f x * g x)) s =
      ∑ k ∈ Finset.range (l + 1),
        (l.choose k : ℝ) * (frobTheta^[k] f) s * (frobTheta^[l - k] g) s := by
  rw [(frobTheta_iterate_mul_eventuallyEq hf hg l).eq_of_nhds,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **L0.6 (germs).** `θ^k (x^λ) = λ^k x^λ` near every `s > 0`. -/
theorem frobTheta_iterate_rpow_eventuallyEq {s : ℝ} (hs : 0 < s) (lam : ℝ) (k : ℕ) :
    frobTheta^[k] (fun x : ℝ ↦ x ^ lam) =ᶠ[𝓝 s] fun x ↦ lam ^ k * x ^ lam := by
  induction k with
  | zero => exact Filter.Eventually.of_forall fun x ↦ by simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (frobTheta_congr ih).trans ?_
    rw [frobTheta_const_mul]
    filter_upwards [lt_mem_nhds hs] with x hx
    simp only [frobTheta]
    rw [Real.deriv_rpow_const, Real.rpow_sub_one hx.ne']
    field_simp
    ring

/-- **L0.6.** `θ^k (x^λ) = λ^k s^λ` at `s > 0`. -/
theorem frobTheta_iterate_rpow {s : ℝ} (hs : 0 < s) (lam : ℝ) (k : ℕ) :
    (frobTheta^[k] (fun x : ℝ ↦ x ^ lam)) s = lam ^ k * s ^ lam :=
  (frobTheta_iterate_rpow_eventuallyEq hs lam k).eq_of_nhds

/-- **L0.7 (conjugation by `s^λ`).** For `s > 0` and `u` analytic at `s`:
`θ^j (x^λ u) = s^λ Σ_{l ≤ j} C(j, l) λ^{j-l} θ^l u` at `s`, i.e. `s^{-λ} θ^j s^λ = (θ + λ)^j`. -/
theorem frobTheta_iterate_rpow_mul {u : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hu : AnalyticAt ℝ u s)
    (lam : ℝ) (j : ℕ) :
    (frobTheta^[j] (fun x ↦ x ^ lam * u x)) s =
      s ^ lam * ∑ l ∈ Finset.range (j + 1),
        (j.choose l : ℝ) * lam ^ (j - l) * (frobTheta^[l] u) s := by
  rw [frobTheta_iterate_mul (frob_analyticAt_rpow_const hs lam) hu j, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : j + 1 - 1 - k = j - k := by omega
  have h2 : j - (j - k) = k := by omega
  rw [h1, h2, frobTheta_iterate_rpow hs, Nat.choose_symm hk']
  ring

/-- **L0.8.** For `s > 0` and `W` differentiable at `s`:
`θ (log^k · W) = k log^{k-1} s · W + log^k s · θ W` at `s` (for `k = 0` the first term is `0`). -/
theorem frobTheta_log_pow_mul {W : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hW : DifferentiableAt ℝ W s)
    (k : ℕ) :
    frobTheta (fun x ↦ Real.log x ^ k * W x) s =
      k * Real.log s ^ (k - 1) * W s + Real.log s ^ k * frobTheta W s := by
  have h1 : HasDerivAt (fun x ↦ Real.log x ^ k * W x)
      ((k : ℝ) * Real.log s ^ (k - 1) * s⁻¹ * W s + Real.log s ^ k * deriv W s) s :=
    ((Real.hasDerivAt_log hs.ne').pow k).mul hW.hasDerivAt
  rw [frobTheta, h1.deriv, frobTheta]
  field_simp

/-- **B.4 (Stirling conversion, germs).** Near a point at which `f` is analytic:
`x^i f^{(i)}(x) = Σ_{j ≤ i} [X^j](X (X - 1) ⋯ (X - i + 1)) · θ^j f (x)`. -/
theorem frob_pow_mul_iteratedDeriv_eventuallyEq {f : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s)
    (i : ℕ) :
    (fun x ↦ x ^ i * iteratedDeriv i f x) =ᶠ[𝓝 s] fun x ↦
      ∑ j ∈ Finset.range (i + 1), (descPochhammer ℝ i).coeff j * (frobTheta^[j] f) x := by
  induction i with
  | zero => exact Filter.Eventually.of_forall fun x ↦ by simp
  | succ i ih =>
    -- `x^{i+1} f^{(i+1)} = θ (x^i f^{(i)}) - i x^i f^{(i)}` near `s`
    have hrec : (fun x ↦ x ^ (i + 1) * iteratedDeriv (i + 1) f x) =ᶠ[𝓝 s] fun x ↦
        frobTheta (fun y ↦ y ^ i * iteratedDeriv i f y) x -
          i * (x ^ i * iteratedDeriv i f x) := by
      filter_upwards [hf.eventually_analyticAt] with x hfx
      have hd : DifferentiableAt ℝ (iteratedDeriv i f) x := by
        rw [iteratedDeriv_eq_iterate]
        exact (hfx.iterated_deriv i).differentiableAt
      have h1 : HasDerivAt (fun y ↦ y ^ i * iteratedDeriv i f y)
          ((i : ℝ) * x ^ (i - 1) * 1 * iteratedDeriv i f x +
            x ^ i * deriv (iteratedDeriv i f) x) x :=
        ((hasDerivAt_id x).pow i).mul hd.hasDerivAt
      simp only [frobTheta]
      rw [h1.deriv, iteratedDeriv_succ]
      cases i with
      | zero => simp
      | succ i =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    refine hrec.trans ?_
    filter_upwards [frobTheta_congr ih, ih, hf.eventually_analyticAt] with x h1 h2 hfx
    have hsum := frobTheta_iterate_sum (Finset.range (i + 1))
      (f := fun j y ↦ (descPochhammer ℝ i).coeff j * (frobTheta^[j] f) y) (s := x)
      (fun j _ ↦ analyticAt_const.mul (frobTheta_iterate_analyticAt hfx j)) 1
    simp only [Function.iterate_one, frobTheta_const_mul, ← Function.iterate_succ_apply']
      at hsum
    rw [h1, h2, hsum]
    set c : ℕ → ℝ := fun j ↦ (descPochhammer ℝ i).coeff j with hc
    set T : ℕ → ℝ := fun j ↦ (frobTheta^[j] f) x with hT
    have hc_top : c (i + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; exact Nat.lt_succ_self i)
    have hsplit : ∑ j ∈ Finset.range (i + 1), c (j + 1) * T (j + 1) + c 0 * T 0 =
        ∑ j ∈ Finset.range (i + 1), c j * T j := by
      rw [← Finset.sum_range_succ' (fun j ↦ c j * T j), Finset.sum_range_succ, hc_top, zero_mul,
        add_zero]
    have hcoef_succ : ∀ j, (descPochhammer ℝ (i + 1)).coeff (j + 1) = c j - c (j + 1) * i := by
      intro j
      rw [descPochhammer_succ_right, ← C_eq_natCast, coeff_mul_X_sub_C]
    have hcoef_zero : (descPochhammer ℝ (i + 1)).coeff 0 = -(c 0 * i) := by
      rw [descPochhammer_succ_right, mul_coeff_zero, ← C_eq_natCast]
      simp [hc]
    rw [Finset.sum_range_succ' _ (i + 1), hcoef_zero]
    simp only [hcoef_succ, sub_mul, Finset.sum_sub_distrib]
    have h3 : ∑ j ∈ Finset.range (i + 1), c (j + 1) * (i : ℝ) * T (j + 1) =
        (i : ℝ) * ∑ j ∈ Finset.range (i + 1), c (j + 1) * T (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h3]
    linear_combination (i : ℝ) * hsplit

/-- **B.4 (Stirling conversion).** For `f` analytic at `s`:
`s^i f^{(i)}(s) = Σ_{j ≤ i} [X^j](X (X - 1) ⋯ (X - i + 1)) · θ^j f (s)`. -/
theorem frob_pow_mul_iteratedDeriv {f : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s) (i : ℕ) :
    s ^ i * iteratedDeriv i f s =
      ∑ j ∈ Finset.range (i + 1), (descPochhammer ℝ i).coeff j * (frobTheta^[j] f) s :=
  (frob_pow_mul_iteratedDeriv_eventuallyEq hf i).eq_of_nhds

end Ising3D
