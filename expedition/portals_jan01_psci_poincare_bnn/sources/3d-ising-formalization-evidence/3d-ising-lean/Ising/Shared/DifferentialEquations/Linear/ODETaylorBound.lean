import Ising.Shared.Analysis.PowerSeries.IteratedDerivPolyMul

/-!
# Geometric bounds on the Taylor coefficients of solutions of a linear ODE at ordinary points
-/

open scoped Polynomial Topology

namespace Ising3D

open Nat in
/-- A sequence whose terms from index `r` on are bounded by `B ≥ 1` times any nonnegative bound
of all earlier terms grows at most geometrically with ratio `B`. -/
theorem geometric_bound_of_recurrence (c : ℕ → ℝ) (r : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (h : ∀ n : ℕ, ∀ S : ℝ, 0 ≤ S → (∀ j < n + r, |c j| ≤ S) → |c (n + r)| ≤ B * S) :
    ∃ C : ℝ, ∀ n : ℕ, |c n| ≤ C * B ^ n := by
  obtain ⟨C, hC0, hCr⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ j < r, |c j| ≤ C :=
    ⟨∑ j ∈ Finset.range r, |c j|, Finset.sum_nonneg fun j _ ↦ abs_nonneg (c j),
      fun j hj ↦ Finset.single_le_sum (fun i _ ↦ abs_nonneg (c i)) (Finset.mem_range.2 hj)⟩
  refine ⟨C, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n r with hnr | hnr
    · calc |c n| ≤ C * 1 := by rw [mul_one]; exact hCr n hnr
        _ ≤ C * B ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ hB) hC0
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, by omega⟩
      rcases Nat.eq_zero_or_eq_succ_pred (m + r) with h0 | hk
      · calc |c (m + r)| ≤ B * 0 := h m 0 le_rfl fun j hj ↦ by omega
          _ = 0 := mul_zero B
          _ ≤ C * B ^ (m + r) := mul_nonneg hC0 (pow_nonneg (by linarith) _)
      · set k := (m + r).pred
        have hS : ∀ j < m + r, |c j| ≤ C * B ^ k := fun j hj ↦
          (ih j hj).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hC0)
        calc |c (m + r)| ≤ B * (C * B ^ k) :=
              h m _ (mul_nonneg hC0 (pow_nonneg (by linarith) _)) hS
          _ = C * B ^ (k + 1) := by ring
          _ = C * B ^ (m + r) := by rw [hk]

open Nat in
/-- The combinatorial factor in the Taylor recurrence: `C(n, k) · k! · (n - k + i)! ≤ (n + r)!`
whenever `k ≤ n` and `i ≤ r`. -/
theorem choose_mul_factorial_mul_factorial_le {n k i r : ℕ} (hk : k ≤ n) (hi : i ≤ r) :
    n.choose k * k ! * (n - k + i)! ≤ (n + r)! := by
  have key : ∀ m N : ℕ, m ≤ N → (m + i)! * N ! ≤ (N + i)! * m ! := by
    intro m N hmN
    induction N, hmN using Nat.le_induction with
    | base => exact le_rfl
    | succ N _ ih =>
      rw [Nat.factorial_succ, show N + 1 + i = (N + i) + 1 by omega, Nat.factorial_succ]
      calc (m + i)! * ((N + 1) * N !) = (N + 1) * ((m + i)! * N !) := by ring
        _ ≤ (N + 1) * ((N + i)! * m !) := Nat.mul_le_mul_left _ ih
        _ ≤ (N + i + 1) * ((N + i)! * m !) := Nat.mul_le_mul_right _ (by omega)
        _ = (N + i + 1) * (N + i)! * m ! := by ring
  have h1 := Nat.choose_mul_factorial_mul_factorial hk
  have h2 := key (n - k) n (Nat.sub_le n k)
  have h3 : (n + i)! ≤ (n + r)! := Nat.factorial_le (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos (n - k))
  calc n.choose k * k ! * (n - k + i)! * (n - k)! = (n - k + i)! * n ! := by
        rw [← h1]; ring
    _ ≤ (n + i)! * (n - k)! := h2
    _ ≤ (n + r)! * (n - k)! := Nat.mul_le_mul_right _ h3

/-- If `g` is analytic near `t₁` and solves `Σ_{i ≤ r} a_i y^{(i)} = 0` near `t₁`, then its
derivatives at `t₁` satisfy the recurrence obtained by differentiating the equation `n` times. -/
theorem sum_choose_iteratedDeriv_eq_zero (a : ℕ → ℝ[X]) (r : ℕ) (g : ℝ → ℝ) (t₁ : ℝ)
    (hg : ∀ᶠ t in 𝓝 t₁, AnalyticAt ℝ g t ∧
      ∑ i ∈ Finset.range (r + 1), (a i).eval t * iteratedDeriv i g t = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ((Polynomial.derivative^[k]) (a i)).eval t₁ *
        iteratedDeriv (n - k + i) g t₁ = 0 := by
  have hg₁ : AnalyticAt ℝ g t₁ := hg.self_of_nhds.1
  have hF : (fun t ↦ ∑ i ∈ Finset.range (r + 1), (a i).eval t * iteratedDeriv i g t) =ᶠ[𝓝 t₁]
      fun _ ↦ (0 : ℝ) := hg.mono fun t ht ↦ ht.2
  have h0 := hF.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_sum] at h0
  · simpa [iteratedDeriv_eval_mul_iteratedDeriv _ _ _ _ _ hg₁, iteratedDeriv_const] using h0
  · intro i _
    have h1 : AnalyticAt ℝ (iteratedDeriv i g) t₁ := by
      rw [iteratedDeriv_eq_iterate]
      exact hg₁.iterated_deriv i
    have h2 : AnalyticAt ℝ (fun x ↦ (a i).eval x) t₁ :=
      AnalyticOnNhd.eval_polynomial (a i) t₁ (Set.mem_univ _)
    exact (h2.fun_mul h1).contDiffAt

open Nat in
/-- One step of the Taylor-coefficient recurrence: if `Σ_{i ≤ r} Σ_{k ≤ n} C(n,k) α_{i,k}
x_{n-k+i} = 0` then `|α_{r,0}| · |x_{n+r} / (n+r)!|` is bounded by `Σ |α_{i,k}| / k!` times any
nonnegative bound `S` of the earlier normalized terms `|x_j / j!|`, `j < n + r`. -/
theorem abs_mul_le_of_recurrence (r n : ℕ) (α : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (h : ∑ i ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * α i k * x (n - k + i) = 0)
    (S : ℝ) (hS : 0 ≤ S) (hx : ∀ j < n + r, |x j / (j ! : ℝ)| ≤ S) :
    |α r 0| * |x (n + r) / ((n + r)! : ℝ)| ≤
      (∑ i ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1), |α i k| / (k ! : ℝ)) * S := by
  classical
  set s := Finset.range (r + 1) ×ˢ Finset.range (n + 1) with hs
  set T : ℕ × ℕ → ℝ := fun p ↦ (n.choose p.2 : ℝ) * α p.1 p.2 * x (n - p.2 + p.1) with hT
  set W : ℕ × ℕ → ℝ := fun p ↦ |α p.1 p.2| / (p.2 ! : ℝ) * ((n + r)! * S)
  have hsum : ∑ p ∈ s, T p = 0 := by
    rw [hs, Finset.sum_product' (f := fun i k ↦ (n.choose k : ℝ) * α i k * x (n - k + i))]
    exact h
  have hmem : ((r, 0) : ℕ × ℕ) ∈ s := by simp [hs]
  have hsplit := Finset.add_sum_erase s T hmem
  have hT0 : T (r, 0) = α r 0 * x (n + r) := by simp [hT]
  have hbound : ∀ p ∈ s.erase (r, 0), |T p| ≤ W p := by
    rintro ⟨i, k⟩ hp
    simp only [hs, Finset.mem_erase, Finset.mem_product, Finset.mem_range, ne_eq,
      Prod.mk.injEq] at hp
    have hj : n - k + i < n + r := by omega
    have hxj : |x (n - k + i)| ≤ ((n - k + i)! : ℝ) * S := by
      have := hx _ hj
      rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)] at this
      linarith
    have hfac : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k + i)! : ℝ) ≤ ((n + r)! : ℝ) := by
      exact_mod_cast choose_mul_factorial_mul_factorial_le (by omega : k ≤ n) (by omega : i ≤ r)
    have hk0 : (0 : ℝ) < (k ! : ℝ) := by positivity
    calc |T (i, k)| = (n.choose k : ℝ) * |α i k| * |x (n - k + i)| := by
          simp only [hT, abs_mul, Nat.abs_cast]
      _ ≤ (n.choose k : ℝ) * |α i k| * (((n - k + i)! : ℝ) * S) := by gcongr
      _ = |α i k| / (k ! : ℝ) * (((n.choose k : ℝ) * (k ! : ℝ) * ((n - k + i)! : ℝ)) * S) := by
          field_simp
      _ ≤ |α i k| / (k ! : ℝ) * (((n + r)! : ℝ) * S) := by gcongr
  have hW0 : ∀ p ∈ s, 0 ≤ W p := fun p _ ↦ by positivity
  have hmain : |α r 0| * |x (n + r)| ≤ ∑ p ∈ s, W p := by
    rw [← abs_mul, ← hT0]
    have : T (r, 0) = -∑ p ∈ s.erase (r, 0), T p := by linarith
    rw [this, abs_neg]
    calc |∑ p ∈ s.erase (r, 0), T p| ≤ ∑ p ∈ s.erase (r, 0), |T p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ s.erase (r, 0), W p := Finset.sum_le_sum hbound
      _ ≤ ∑ p ∈ s, W p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun p hp _ ↦ hW0 p hp
  have hWsum : ∑ p ∈ s, W p = (∑ i ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1),
      |α i k| / (k ! : ℝ)) * (((n + r)! : ℝ) * S) := by
    rw [hs, Finset.sum_product' (f := fun i k ↦ |α i k| / (k ! : ℝ) * ((n + r)! * S)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  have hpos : (0 : ℝ) < ((n + r)! : ℝ) := by positivity
  rw [abs_div, Nat.abs_cast, ← mul_div_assoc, div_le_iff₀ hpos]
  nlinarith [hmain, hWsum]

/-- Let `Σ_{i ≤ r} a_i(t) y^{(i)}(t) = 0` be a linear ODE with polynomial coefficients whose
leading coefficient `a_r` has no zero on `[u, v]`. Then there is a constant `B`, depending only on
the equation and the interval, such that the Taylor coefficients at any `t₁ ∈ [u, v]` of any
solution analytic near `t₁` grow at most like `C · B^n`. -/
theorem exists_taylor_bound_of_ode (a : ℕ → ℝ[X]) (r : ℕ) (u v : ℝ)
    (hlead : ∀ t ∈ Set.Icc u v, (a r).eval t ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (g : ℝ → ℝ) (t₁ : ℝ), t₁ ∈ Set.Icc u v →
      (∀ᶠ t in 𝓝 t₁, AnalyticAt ℝ g t ∧
        ∑ i ∈ Finset.range (r + 1), (a i).eval t * iteratedDeriv i g t = 0) →
      ∃ C : ℝ, ∀ n : ℕ, |iteratedDeriv n g t₁| / (n.factorial : ℝ) ≤ C * B ^ n := by
  set Φ : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.range (r + 1),
    ∑ k ∈ Finset.range ((a i).natDegree + 1),
      |((Polynomial.derivative^[k]) (a i)).eval t| / (k.factorial : ℝ)
  have hΦc : Continuous Φ :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
      (Polynomial.continuous ((Polynomial.derivative^[k]) (a i))).abs.div_const _
  have hcont : ContinuousOn (fun t ↦ Φ t / |(a r).eval t|) (Set.Icc u v) :=
    hΦc.continuousOn.div (Polynomial.continuous (a r)).abs.continuousOn
      fun t ht ↦ abs_ne_zero.2 (hlead t ht)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 1 M, lt_max_of_lt_left one_pos, fun g t₁ ht₁ hg ↦ ?_⟩
  have hB : 1 ≤ max 1 M := le_max_left _ _
  have hpos : 0 < |(a r).eval t₁| := abs_pos.2 (hlead t₁ ht₁)
  have hΦB : Φ t₁ ≤ max 1 M * |(a r).eval t₁| := by
    rw [← div_le_iff₀ hpos]
    exact (le_abs_self _).trans ((hM t₁ ht₁).trans (le_max_right _ _))
  suffices hrec : ∀ n : ℕ, ∀ S : ℝ, 0 ≤ S →
      (∀ j < n + r, |iteratedDeriv j g t₁ / (j.factorial : ℝ)| ≤ S) →
      |iteratedDeriv (n + r) g t₁ / ((n + r).factorial : ℝ)| ≤ max 1 M * S by
    obtain ⟨C, hC⟩ := geometric_bound_of_recurrence
      (fun j ↦ iteratedDeriv j g t₁ / (j.factorial : ℝ)) r (max 1 M) hB hrec
    exact ⟨C, fun n ↦ by simpa [abs_div] using hC n⟩
  intro n S hS hprev
  have h1 := abs_mul_le_of_recurrence r n
    (fun i k ↦ ((Polynomial.derivative^[k]) (a i)).eval t₁) (fun j ↦ iteratedDeriv j g t₁)
    (sum_choose_iteratedDeriv_eq_zero a r g t₁ hg n) S hS hprev
  have htrunc : ∀ i ∈ Finset.range (r + 1),
      ∑ k ∈ Finset.range (n + 1),
        |((Polynomial.derivative^[k]) (a i)).eval t₁| / (k.factorial : ℝ) ≤
      ∑ k ∈ Finset.range ((a i).natDegree + 1),
        |((Polynomial.derivative^[k]) (a i)).eval t₁| / (k.factorial : ℝ) := by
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
  have key : |(a r).eval t₁| * |iteratedDeriv (n + r) g t₁ / ((n + r).factorial : ℝ)| ≤
      |(a r).eval t₁| * (max 1 M * S) := by
    calc _ ≤ _ := h1
      _ ≤ Φ t₁ * S := mul_le_mul_of_nonneg_right hsum hS
      _ ≤ max 1 M * |(a r).eval t₁| * S := mul_le_mul_of_nonneg_right hΦB hS
      _ = |(a r).eval t₁| * (max 1 M * S) := by ring
  exact le_of_mul_le_mul_left key hpos

end Ising3D
