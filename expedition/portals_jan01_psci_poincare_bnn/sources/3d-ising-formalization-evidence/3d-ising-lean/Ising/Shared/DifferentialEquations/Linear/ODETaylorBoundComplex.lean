import Ising.Shared.Analysis.PowerSeries.LeibnizComplex
import Ising.Shared.DifferentialEquations.Linear.ODETaylorBound

/-!
# Geometric bounds on Taylor coefficients of solutions of a linear ODE at ordinary points, over `ℂ`
-/

open scoped Polynomial Topology

namespace Ising3D

/-- A nonnegative sequence whose terms from index `r` on are bounded by `B ≥ 1` times any
nonnegative bound of all earlier terms satisfies `c n ≤ (Σ_{j < r} c j) · B ^ n`. -/
theorem geometric_bound_of_recurrence_explicit (c : ℕ → ℝ) (r : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (hc : ∀ n, 0 ≤ c n)
    (h : ∀ n : ℕ, ∀ S : ℝ, 0 ≤ S → (∀ j < n + r, c j ≤ S) → c (n + r) ≤ B * S) :
    ∀ n : ℕ, c n ≤ (∑ j ∈ Finset.range r, c j) * B ^ n := by
  set C := ∑ j ∈ Finset.range r, c j
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ hc j
  have hCr : ∀ j < r, c j ≤ C := fun j hj ↦
    Finset.single_le_sum (fun i _ ↦ hc i) (Finset.mem_range.2 hj)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n r with hnr | hnr
    · calc c n ≤ C * 1 := by rw [mul_one]; exact hCr n hnr
        _ ≤ C * B ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ hB) hC0
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, by omega⟩
      rcases Nat.eq_zero_or_eq_succ_pred (m + r) with h0 | hk
      · calc c (m + r) ≤ B * 0 := h m 0 le_rfl fun j hj ↦ by omega
          _ = 0 := mul_zero B
          _ ≤ C * B ^ (m + r) := mul_nonneg hC0 (pow_nonneg (by linarith) _)
      · set k := (m + r).pred
        have hS : ∀ j < m + r, c j ≤ C * B ^ k := fun j hj ↦
          (ih j hj).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hC0)
        calc c (m + r) ≤ B * (C * B ^ k) :=
              h m _ (mul_nonneg hC0 (pow_nonneg (by linarith) _)) hS
          _ = C * B ^ (k + 1) := by ring
          _ = C * B ^ (m + r) := by rw [hk]

/-- If `g` is holomorphic near `z₁` and solves `Σ_{i ≤ r} a_i y^{(i)} = 0` near `z₁`, then its
derivatives at `z₁` satisfy the recurrence obtained by differentiating the equation `n` times. -/
theorem sum_choose_iteratedDeriv_eq_zero_complex (a : ℕ → ℂ[X]) (r : ℕ) (g : ℂ → ℂ) (z₁ : ℂ)
    (hg : ∀ᶠ z in 𝓝 z₁, AnalyticAt ℂ g z ∧
      ∑ i ∈ Finset.range (r + 1), (a i).eval z * iteratedDeriv i g z = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * ((Polynomial.derivative^[k]) (a i)).eval z₁ *
        iteratedDeriv (n - k + i) g z₁ = 0 := by
  have hg₁ : AnalyticAt ℂ g z₁ := hg.self_of_nhds.1
  have hF : (fun z ↦ ∑ i ∈ Finset.range (r + 1), (a i).eval z * iteratedDeriv i g z) =ᶠ[𝓝 z₁]
      fun _ ↦ (0 : ℂ) := hg.mono fun z hz ↦ hz.2
  have h0 := hF.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_sum] at h0
  · simpa [iteratedDeriv_eval_mul_iteratedDeriv_complex _ _ _ _ _ hg₁, iteratedDeriv_const]
      using h0
  · intro i _
    have h1 : AnalyticAt ℂ (iteratedDeriv i g) z₁ := by
      rw [iteratedDeriv_eq_iterate]
      exact hg₁.iterated_deriv i
    have h2 : AnalyticAt ℂ (fun x ↦ (a i).eval x) z₁ :=
      AnalyticOnNhd.eval_polynomial (a i) z₁ (Set.mem_univ _)
    exact (h2.fun_mul h1).contDiffAt

open Nat in
/-- One step of the Taylor-coefficient recurrence over `ℂ`: if `Σ_{i ≤ r} Σ_{k ≤ n} C(n,k)
α_{i,k} x_{n-k+i} = 0` then `‖α_{r,0}‖ · ‖x_{n+r}‖ / (n+r)!` is bounded by `Σ ‖α_{i,k}‖ / k!`
times any nonnegative bound `S` of the earlier normalized terms `‖x_j‖ / j!`, `j < n + r`. -/
theorem norm_mul_le_of_recurrence_complex (r n : ℕ) (α : ℕ → ℕ → ℂ) (x : ℕ → ℂ)
    (h : ∑ i ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * α i k * x (n - k + i) = 0)
    (S : ℝ) (hS : 0 ≤ S) (hx : ∀ j < n + r, ‖x j‖ / (j ! : ℝ) ≤ S) :
    ‖α r 0‖ * (‖x (n + r)‖ / ((n + r)! : ℝ)) ≤
      (∑ i ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1), ‖α i k‖ / (k ! : ℝ)) * S := by
  classical
  set s := Finset.range (r + 1) ×ˢ Finset.range (n + 1) with hs
  set T : ℕ × ℕ → ℂ := fun p ↦ (n.choose p.2 : ℂ) * α p.1 p.2 * x (n - p.2 + p.1) with hT
  set W : ℕ × ℕ → ℝ := fun p ↦ ‖α p.1 p.2‖ / (p.2 ! : ℝ) * ((n + r)! * S)
  have hsum : ∑ p ∈ s, T p = 0 := by
    rw [hs, Finset.sum_product' (f := fun i k ↦ (n.choose k : ℂ) * α i k * x (n - k + i))]
    exact h
  have hmem : ((r, 0) : ℕ × ℕ) ∈ s := by simp [hs]
  have hsplit := Finset.add_sum_erase s T hmem
  have hT0 : T (r, 0) = α r 0 * x (n + r) := by simp [hT]
  have hbound : ∀ p ∈ s.erase (r, 0), ‖T p‖ ≤ W p := by
    rintro ⟨i, k⟩ hp
    simp only [hs, Finset.mem_erase, Finset.mem_product, Finset.mem_range, ne_eq,
      Prod.mk.injEq] at hp
    have hj : n - k + i < n + r := by omega
    have hxj : ‖x (n - k + i)‖ ≤ ((n - k + i)! : ℝ) * S := by
      have := hx _ hj
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hfac : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k + i)! : ℝ) ≤ ((n + r)! : ℝ) := by
      exact_mod_cast choose_mul_factorial_mul_factorial_le (by omega : k ≤ n) (by omega : i ≤ r)
    have hk0 : (0 : ℝ) < (k ! : ℝ) := by positivity
    calc ‖T (i, k)‖ = (n.choose k : ℝ) * ‖α i k‖ * ‖x (n - k + i)‖ := by
          simp only [hT, norm_mul, Complex.norm_natCast]
      _ ≤ (n.choose k : ℝ) * ‖α i k‖ * (((n - k + i)! : ℝ) * S) := by gcongr
      _ = ‖α i k‖ / (k ! : ℝ) * (((n.choose k : ℝ) * (k ! : ℝ) * ((n - k + i)! : ℝ)) * S) := by
          field_simp
      _ ≤ ‖α i k‖ / (k ! : ℝ) * (((n + r)! : ℝ) * S) := by gcongr
  have hW0 : ∀ p ∈ s, 0 ≤ W p := fun p _ ↦ by positivity
  have hmain : ‖α r 0‖ * ‖x (n + r)‖ ≤ ∑ p ∈ s, W p := by
    rw [← norm_mul, ← hT0]
    have : T (r, 0) = -∑ p ∈ s.erase (r, 0), T p := eq_neg_of_add_eq_zero_left (hsplit.trans hsum)
    rw [this, norm_neg]
    calc ‖∑ p ∈ s.erase (r, 0), T p‖ ≤ ∑ p ∈ s.erase (r, 0), ‖T p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ s.erase (r, 0), W p := Finset.sum_le_sum hbound
      _ ≤ ∑ p ∈ s, W p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun p hp _ ↦ hW0 p hp
  have hWsum : ∑ p ∈ s, W p = (∑ i ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1),
      ‖α i k‖ / (k ! : ℝ)) * (((n + r)! : ℝ) * S) := by
    rw [hs, Finset.sum_product' (f := fun i k ↦ ‖α i k‖ / (k ! : ℝ) * ((n + r)! * S)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  have hpos : (0 : ℝ) < ((n + r)! : ℝ) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  nlinarith [hmain, hWsum]

/-- Let `Σ_{i ≤ r} a_i(z) y^{(i)}(z) = 0` be a linear ODE with polynomial coefficients whose
leading coefficient `a_r` has no zero on the compact set `K ⊆ ℂ`. Then there is a constant `B`,
depending only on the equation and on `K`, such that the Taylor coefficients at any `z₁ ∈ K` of
any solution holomorphic near `z₁` are bounded by `C · B^n`, where `C` is the sum of the absolute
values of the first `r` Taylor coefficients. -/
theorem exists_taylor_bound_of_ode_complex (a : ℕ → ℂ[X]) (r : ℕ) (K : Set ℂ) (hK : IsCompact K)
    (hlead : ∀ z ∈ K, (a r).eval z ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (g : ℂ → ℂ) (z₁ : ℂ), z₁ ∈ K →
      (∀ᶠ z in 𝓝 z₁, AnalyticAt ℂ g z ∧
        ∑ i ∈ Finset.range (r + 1), (a i).eval z * iteratedDeriv i g z = 0) →
      ∀ n : ℕ, ‖iteratedDeriv n g z₁‖ / (n.factorial : ℝ) ≤
        (∑ j ∈ Finset.range r, ‖iteratedDeriv j g z₁‖ / (j.factorial : ℝ)) * B ^ n := by
  set Φ : ℂ → ℝ := fun z ↦ ∑ i ∈ Finset.range (r + 1),
    ∑ k ∈ Finset.range ((a i).natDegree + 1),
      ‖((Polynomial.derivative^[k]) (a i)).eval z‖ / (k.factorial : ℝ)
  have hΦc : Continuous Φ :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
      (Polynomial.continuous ((Polynomial.derivative^[k]) (a i))).norm.div_const _
  have hcont : ContinuousOn (fun z ↦ Φ z / ‖(a r).eval z‖) K :=
    hΦc.continuousOn.div (Polynomial.continuous (a r)).norm.continuousOn
      fun z hz ↦ norm_ne_zero_iff.2 (hlead z hz)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max 1 M, lt_max_of_lt_left one_pos, fun g z₁ hz₁ hg ↦ ?_⟩
  have hB : 1 ≤ max 1 M := le_max_left _ _
  have hpos : 0 < ‖(a r).eval z₁‖ := norm_pos_iff.2 (hlead z₁ hz₁)
  have hΦB : Φ z₁ ≤ max 1 M * ‖(a r).eval z₁‖ := by
    rw [← div_le_iff₀ hpos]
    exact (le_abs_self _).trans ((hM z₁ hz₁).trans (le_max_right _ _))
  refine geometric_bound_of_recurrence_explicit
    (fun j ↦ ‖iteratedDeriv j g z₁‖ / (j.factorial : ℝ)) r (max 1 M) hB
    (fun j ↦ by positivity) ?_
  intro n S hS hprev
  have h1 := norm_mul_le_of_recurrence_complex r n
    (fun i k ↦ ((Polynomial.derivative^[k]) (a i)).eval z₁) (fun j ↦ iteratedDeriv j g z₁)
    (sum_choose_iteratedDeriv_eq_zero_complex a r g z₁ hg n) S hS hprev
  have htrunc : ∀ i ∈ Finset.range (r + 1),
      ∑ k ∈ Finset.range (n + 1),
        ‖((Polynomial.derivative^[k]) (a i)).eval z₁‖ / (k.factorial : ℝ) ≤
      ∑ k ∈ Finset.range ((a i).natDegree + 1),
        ‖((Polynomial.derivative^[k]) (a i)).eval z₁‖ / (k.factorial : ℝ) := by
    intro i _
    rcases le_total (n + 1) ((a i).natDegree + 1) with hle | hle
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hle)
        fun k _ _ ↦ by positivity
    · refine (Finset.sum_subset (Finset.range_subset_range.2 hle) fun k hk hk' ↦ ?_).ge
      simp only [Finset.mem_range, not_lt] at hk hk'
      rw [Polynomial.iterate_derivative_eq_zero (by omega)]
      simp
  have hsum := Finset.sum_le_sum htrunc
  rw [Function.iterate_zero_apply] at h1
  have key : ‖(a r).eval z₁‖ * (‖iteratedDeriv (n + r) g z₁‖ / ((n + r).factorial : ℝ)) ≤
      ‖(a r).eval z₁‖ * (max 1 M * S) := by
    calc _ ≤ _ := h1
      _ ≤ Φ z₁ * S := mul_le_mul_of_nonneg_right hsum hS
      _ ≤ max 1 M * ‖(a r).eval z₁‖ * S := mul_le_mul_of_nonneg_right hΦB hS
      _ = ‖(a r).eval z₁‖ * (max 1 M * S) := by ring
  exact le_of_mul_le_mul_left key hpos

end Ising3D
