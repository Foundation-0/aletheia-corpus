import Ising.Shared.DifferentialEquations.Frobenius.Definitions

/-!
# Taylor coefficients at `0` (stage TC of the local Frobenius theory)

API for `frobTc f m = f^{(m)}(0) / m!` on functions analytic at `0`: linearity, the Cauchy
product, the action of Euler's operator (`θ` multiplies the `m`-th coefficient by `m`), the
identity principle, realisation of a geometrically bounded sequence as the Taylor coefficients
of an analytic germ, and the geometric bound on the Taylor coefficients of an analytic germ.

All statements of this file are proved.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- **TC.1 (sums of two).** Taylor coefficients are additive. -/
theorem frobTc_add {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (m : ℕ) :
    frobTc (fun x ↦ f x + g x) m = frobTc f m + frobTc g m := by
  simp only [frobTc]
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

/-- **TC.1 (scalars).** Taylor coefficients commute with multiplication by a constant (no
regularity needed). -/
theorem frobTc_const_mul (c : ℝ) (f : ℝ → ℝ) (m : ℕ) :
    frobTc (fun x ↦ c * f x) m = c * frobTc f m := by
  simp only [frobTc]
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

/-- **TC.1 (finite sums).** Taylor coefficients commute with finite sums. -/
theorem frobTc_sum {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ I, AnalyticAt ℝ (f i) 0) (m : ℕ) :
    frobTc (fun x ↦ ∑ i ∈ I, f i x) m = ∑ i ∈ I, frobTc (f i) m := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [frobTc]
  | insert i I hi ih =>
    have h1 : AnalyticAt ℝ (fun x ↦ ∑ k ∈ I, f k x) 0 :=
      Finset.analyticAt_fun_sum _ fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hi]
    rw [frobTc_add (hf i (Finset.mem_insert_self i I)) h1,
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- **TC.2 (Cauchy product).** `tc (f g) N = Σ_{k ≤ N} tc f k · tc g (N - k)`. -/
theorem frobTc_mul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (N : ℕ) :
    frobTc (fun x ↦ f x * g x) N =
      ∑ k ∈ Finset.range (N + 1), frobTc f k * frobTc g (N - k) := by
  simp only [frobTc]
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (N.choose k : ℝ) * k.factorial * (N - k).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hc : (N.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk').ne'
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hNk : ((N - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - k).factorial_ne_zero
  rw [← h1]
  field_simp

/-- **TC.3.** Euler's operator multiplies the `m`-th Taylor coefficient by `m`. -/
theorem frobTc_theta {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (m : ℕ) :
    frobTc (frobTheta f) m = m * frobTc f m := by
  cases m with
  | zero => simp [frobTc, frobTheta]
  | succ m =>
    unfold frobTc frobTheta
    have hid : AnalyticAt ℝ (fun x : ℝ ↦ x) 0 := analyticAt_id
    rw [iteratedDeriv_fun_mul hid.contDiffAt hf.deriv.contDiffAt, Finset.sum_eq_single 1]
    · have h1 : iteratedDeriv 1 (fun x : ℝ ↦ x) 0 = 1 := by
        rw [iteratedDeriv_fun_id_zero]
        simp
      have h2 : iteratedDeriv (m + 1 - 1) (deriv f) 0 = iteratedDeriv (m + 1) f 0 := by
        rw [Nat.add_sub_cancel, iteratedDeriv_succ']
      rw [h1, h2, Nat.choose_one_right]
      ring
    · intro b _ hb
      rw [iteratedDeriv_fun_id_zero]
      simp only [hb, ↓reduceIte]
      ring
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **TC.7.** `θ^l` multiplies the `m`-th Taylor coefficient by `m^l`. -/
theorem frobTc_theta_iterate {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (l m : ℕ) :
    frobTc (frobTheta^[l] f) m = (m : ℝ) ^ l * frobTc f m := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', frobTc_theta (frobTheta_iterate_analyticAt hf l), ih]
    ring

/-- **TC.4 (identity principle).** Two functions analytic at `0` with the same Taylor
coefficients agree near `0`. -/
theorem frob_eventuallyEq_of_frobTc_eq {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (h : ∀ m, frobTc f m = frobTc g m) : f =ᶠ[𝓝 0] g := by
  have hd : ∀ n, iteratedDeriv n (fun x ↦ f x - g x) 0 = 0 := by
    intro n
    have h1 := h n
    simp only [frobTc] at h1
    have h2 : iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
      have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp at h1
      exact h1
    rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, h2, sub_self]
  have h0 := eventuallyEq_zero_of_iteratedDeriv_eq_zero (hf.sub hg) hd
  filter_upwards [h0] with x hx
  have : f x - g x = 0 := hx
  linarith

/-- **TC.5 (realisation).** A geometrically bounded sequence is the sequence of Taylor
coefficients of a function analytic at `0`. -/
theorem frob_exists_analyticAt_of_geometric (a : ℕ → ℝ) (C Q : ℝ) (hQ : 0 < Q)
    (ha : ∀ m, |a m| ≤ C * Q ^ m) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ ∀ m, frobTc F m = a m := by
  have hQinv : 0 < Q⁻¹ := inv_pos.mpr hQ
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a with hp
  set r : NNReal := Q⁻¹.toNNReal with hr
  have hrQ : (r : ℝ) = Q⁻¹ := Real.coe_toNNReal _ hQinv.le
  have hrad : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound C fun n ↦ ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, hrQ, Real.norm_eq_abs]
    calc |a n| * Q⁻¹ ^ n ≤ C * Q ^ n * Q⁻¹ ^ n := by
          gcongr
          exact ha n
      _ = C := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hQ.ne', one_pow, mul_one]
  have hrpos : (0 : ENNReal) < r := by simp [hr, hQ]
  have hS : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall (hrpos.trans_le hrad)
  refine ⟨p.sum, hS.analyticAt, fun m ↦ ?_⟩
  have h1 := iteratedDeriv_zero_eq_of_hasFPowerSeriesAt p.sum a hS.hasFPowerSeriesAt m
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [frobTc, h1]
  field_simp

/-- **TC.6 (Cauchy bound).** The Taylor coefficients of a function analytic at `0` are
geometrically bounded. -/
theorem frob_exists_geometric_bound_frobTc {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ C Q : ℝ, 0 < Q ∧ ∀ m, |frobTc f m| ≤ C * Q ^ m := by
  have hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ (frobTc f)) 0 :=
    hf.hasFPowerSeriesAt
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  obtain ⟨C, -, hC⟩ :=
    (FormalMultilinearSeries.ofScalars ℝ (frobTc f)).norm_mul_pow_le_of_lt_radius hr
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  refine ⟨C, (r : ℝ)⁻¹, inv_pos.mpr hr0', fun m ↦ ?_⟩
  have h1 := hC m
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] at h1
  have h2 : (0 : ℝ) < (r : ℝ) ^ m := pow_pos hr0' m
  rw [inv_pow]
  calc |frobTc f m| = |frobTc f m| * (r : ℝ) ^ m * ((r : ℝ) ^ m)⁻¹ := by field_simp
    _ ≤ C * ((r : ℝ) ^ m)⁻¹ := by gcongr

end Ising3D
