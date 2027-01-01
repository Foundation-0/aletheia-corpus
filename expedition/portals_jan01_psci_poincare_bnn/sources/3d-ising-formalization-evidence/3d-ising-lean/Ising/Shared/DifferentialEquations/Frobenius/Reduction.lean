import Ising.Shared.DifferentialEquations.Frobenius.Theta

/-!
# Reduction of order (stage G1 of the local Frobenius theory)

Let `L = Σ_{j ≤ n} m_j θ^j` and let `y = s^ρ φ` solve `L y = 0`.  Writing a function as
`s^ρ φ u`, one has `L (s^ρ φ u) = s^ρ Σ_k μ_k θ^k u` with explicit coefficients `μ_k`
(`frobRedCoeff`); `μ_0 = s^{-ρ} L y = 0`, so `v = θ u` satisfies the operator
`Σ_{k ≤ n-1} μ_{k+1} θ^k` of order `n - 1`, whose indicial polynomial is
`divX (taylor ρ P₀)`: its exponents are `r - ρ` for the exponents `r` of `L`, one copy of `ρ`
removed.

* `frobThetaOp_rpow_mul_mul` (proved, R.1) — the operator identity;
* `frobFuchsRat_red` (proved, R.3–R.4) — the reduced operator is Fuchsian with rational
  exponents;
* `frobRedCoeff_zero_eq_zero`, `frobThetaOp_rpow_mul_mul_of_solution` (proved, R.2).

All statements of this file are proved.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- Coefficients of the conjugated operator `s^{-ρ} L s^ρ = Σ_l m'_l θ^l`:
`m'_l = Σ_{j ≤ n} C(j, l) ρ^{j-l} m_j` (the binomial coefficient kills the terms `j < l`). -/
noncomputable def frobConjCoeff (m : ℕ → ℝ → ℝ) (n : ℕ) (ρ : ℝ) (l : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (j.choose l : ℝ) * ρ ^ (j - l) * m j s

/-- Coefficients of `s^{-ρ} L (s^ρ φ ·) = Σ_k μ_k θ^k`:
`μ_k = Σ_{l ≤ n} C(l, k) m'_l θ^{l-k} φ` (the binomial coefficient kills the terms `l < k`). -/
noncomputable def frobRedCoeff (m : ℕ → ℝ → ℝ) (n : ℕ) (ρ : ℝ) (φ : ℝ → ℝ) (k : ℕ) (s : ℝ) :
    ℝ :=
  ∑ l ∈ Finset.range (n + 1),
    (l.choose k : ℝ) * frobConjCoeff m n ρ l s * (frobTheta^[l - k] φ) s

/-- **R.1 (operator identity).** For `s > 0` and `φ`, `u` analytic at `s`:
`L (x^ρ φ u) (s) = s^ρ Σ_{k ≤ n} μ_k(s) θ^k u (s)`. -/
theorem frobThetaOp_rpow_mul_mul (m : ℕ → ℝ → ℝ) (n : ℕ) (ρ : ℝ) {φ u : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hφ : AnalyticAt ℝ φ s) (hu : AnalyticAt ℝ u s) :
    frobThetaOp m n (fun x ↦ x ^ ρ * (φ x * u x)) s =
      s ^ ρ * ∑ k ∈ Finset.range (n + 1), frobRedCoeff m n ρ φ k s * (frobTheta^[k] u) s := by
  have hφu : AnalyticAt ℝ (fun x ↦ φ x * u x) s := hφ.mul hu
  have hcomm : (fun x ↦ φ x * u x) = fun x ↦ u x * φ x := funext fun x ↦ mul_comm _ _
  -- Leibniz for `φ u`, with the sum extended to `range (n + 1)`
  have hE2 : ∀ l ∈ Finset.range (n + 1), (frobTheta^[l] (fun x ↦ φ x * u x)) s =
      ∑ k ∈ Finset.range (n + 1),
        (l.choose k : ℝ) * (frobTheta^[k] u) s * (frobTheta^[l - k] φ) s := by
    intro l hl
    rw [hcomm, frobTheta_iterate_mul hu hφ l]
    refine Finset.sum_subset (Finset.range_subset_range.mpr
      (Nat.succ_le_of_lt (Finset.mem_range.mp hl))) fun k _ hk ↦ ?_
    have hlk : l < k := by
      by_contra hcon
      exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hcon)))
    rw [Nat.choose_eq_zero_of_lt hlk]
    simp
  -- conjugation by `x^ρ`, with the sum extended to `range (n + 1)`
  have hE1 : ∀ j ∈ Finset.range (n + 1), (frobTheta^[j] (fun x ↦ x ^ ρ * (φ x * u x))) s =
      s ^ ρ * ∑ l ∈ Finset.range (n + 1),
        (j.choose l : ℝ) * ρ ^ (j - l) * (frobTheta^[l] (fun x ↦ φ x * u x)) s := by
    intro j hj
    rw [frobTheta_iterate_rpow_mul hs hφu ρ j]
    congr 1
    refine Finset.sum_subset (Finset.range_subset_range.mpr
      (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) fun l _ hl ↦ ?_
    have hjl : j < l := by
      by_contra hcon
      exact hl (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hcon)))
    rw [Nat.choose_eq_zero_of_lt hjl]
    simp
  unfold frobThetaOp frobRedCoeff frobConjCoeff
  calc ∑ j ∈ Finset.range (n + 1), m j s * (frobTheta^[j] (fun x ↦ x ^ ρ * (φ x * u x))) s
      = ∑ j ∈ Finset.range (n + 1), m j s * (s ^ ρ * ∑ l ∈ Finset.range (n + 1),
          (j.choose l : ℝ) * ρ ^ (j - l) * ∑ k ∈ Finset.range (n + 1),
            (l.choose k : ℝ) * (frobTheta^[k] u) s * (frobTheta^[l - k] φ) s) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hE1 j hj]
        congr 2
        exact Finset.sum_congr rfl fun l hl ↦ by rw [hE2 l hl]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- **R.3 (conjugated coefficients at `0`).** `m'_l(0)` is the `l`-th Taylor coefficient at `ρ`
of the indicial polynomial. -/
theorem frobConjCoeff_apply_zero (m : ℕ → ℝ → ℝ) (n : ℕ) (ρ : ℝ) (l : ℕ) :
    frobConjCoeff m n ρ l 0 = (taylor ρ (frobIndicial m n)).coeff l := by
  rw [taylor_coeff, frobIndicial, map_sum, eval_finsetSum]
  unfold frobConjCoeff
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [C_mul_X_pow_eq_monomial, hasseDeriv_monomial, eval_monomial]
  ring

/-- **R.3 (reduced coefficients at `0`).** If `φ(0) = 1` then `μ_k(0) = m'_k(0)`: the terms with
`θ^i φ`, `i ≥ 1`, vanish at `0`. -/
theorem frobRedCoeff_apply_zero (m : ℕ → ℝ → ℝ) (n : ℕ) (ρ : ℝ) {φ : ℝ → ℝ} (hφ0 : φ 0 = 1)
    (k : ℕ) :
    frobRedCoeff m n ρ φ k 0 = frobConjCoeff m n ρ k 0 := by
  unfold frobRedCoeff
  by_cases hk : k ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single k]
    · simp [hφ0]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [Nat.choose_eq_zero_of_lt h]
        simp
      · obtain ⟨d, hd⟩ : ∃ d, l - k = d + 1 := ⟨l - k - 1, by omega⟩
        rw [hd, frobTheta_iterate_succ_apply_zero, mul_zero]
    · intro h
      exact absurd hk h
  · have hkn : n < k := by
      by_contra hcon
      exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hcon)))
    rw [Finset.sum_eq_zero, frobConjCoeff, Finset.sum_eq_zero]
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · intro l hl
      have hl' := Finset.mem_range.mp hl
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-- **R.4 (the exponent shift).** If `φ(0) = 1`, the indicial polynomial of the reduced
operator `Σ_{k ≤ n} μ_{k+1} θ^k` is `divX (taylor ρ P₀)`. -/
theorem frobIndicial_red (m : ℕ → ℝ → ℝ) (n : ℕ) (ρ : ℝ) {φ : ℝ → ℝ} (hφ0 : φ 0 = 1) :
    frobIndicial (fun k ↦ frobRedCoeff m (n + 1) ρ φ (k + 1)) n =
      divX (taylor ρ (frobIndicial m (n + 1))) := by
  ext k
  rw [frobIndicial_coeff, coeff_divX]
  split_ifs with hk
  · rw [frobRedCoeff_apply_zero m (n + 1) ρ hφ0, frobConjCoeff_apply_zero]
  · symm
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [natDegree_taylor]
    exact lt_of_le_of_lt (frobIndicial_natDegree_le m (n + 1)) (by omega)

/-- **R.3–R.4 (the reduced operator).** If `L = Σ_{j ≤ n+1} m_j θ^j` is Fuchsian with rational
exponents `R`, `ρ ∈ R`, and `φ` is analytic at `0` with `φ(0) = 1`, then the operator
`Σ_{k ≤ n} μ_{k+1} θ^k` is Fuchsian with rational exponents `{r - ρ : r ∈ R.erase ρ}`; its
leading coefficient at `0` is `m_{n+1}(0)` and its indicial polynomial is
`divX (taylor ρ P₀)`. -/
theorem frobFuchsRat_red {m : ℕ → ℝ → ℝ} {n : ℕ} {R : Multiset ℚ}
    (hF : FrobFuchsRat m (n + 1) R) {ρ : ℚ} (hρ : ρ ∈ R) {φ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0)
    (hφ0 : φ 0 = 1) :
    FrobFuchsRat (fun k ↦ frobRedCoeff m (n + 1) (ρ : ℝ) φ (k + 1)) n
      ((R.erase ρ).map fun r ↦ r - ρ) := by
  have hlead : frobRedCoeff m (n + 1) (ρ : ℝ) φ (n + 1) 0 = m (n + 1) 0 := by
    rw [frobRedCoeff_apply_zero m (n + 1) (ρ : ℝ) hφ0, frobConjCoeff, Finset.sum_eq_single (n + 1)]
    · simp
    · intro j hj hne
      have hlt : j < n + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  have htaylor : taylor (ρ : ℝ) (R.map fun r : ℚ ↦ X - C (r : ℝ)).prod =
      (R.map fun r : ℚ ↦ X - C ((r : ℝ) - ρ)).prod := by
    rw [← taylorAlgHom_apply, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp only [Function.comp_apply, taylorAlgHom_apply, map_sub, taylor_X, taylor_C]
    ring
  have hprod : (R.map fun r : ℚ ↦ X - C ((r : ℝ) - ρ)).prod =
      X * ((R.erase ρ).map fun r : ℚ ↦ X - C ((r : ℝ) - ρ)).prod := by
    conv_lhs => rw [← Multiset.cons_erase hρ]
    rw [Multiset.map_cons, Multiset.prod_cons, sub_self, map_zero, sub_zero]
  have hdivX : ∀ Q : ℝ[X], divX (X * Q) = Q := by
    intro Q
    ext k
    rw [coeff_divX, coeff_X_mul]
  refine ⟨fun j _ ↦ ?_, ?_, ?_, ?_⟩
  · change AnalyticAt ℝ (fun s ↦ frobRedCoeff m (n + 1) (ρ : ℝ) φ (j + 1) s) 0
    unfold frobRedCoeff frobConjCoeff
    exact Finset.analyticAt_fun_sum _ fun l _ ↦ (analyticAt_const.mul
      (Finset.analyticAt_fun_sum _ fun i hi ↦ analyticAt_const.mul
        (hF.analyticAt i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))).mul
      (frobTheta_iterate_analyticAt hφ _)
  · rw [hlead]
    exact hF.lead_ne
  · rw [Multiset.card_map, Multiset.card_erase_of_mem hρ, hF.card_eq]
    rfl
  · rw [frobIndicial_red m n (ρ : ℝ) hφ0, hF.indicial_eq]
    rw [hlead, taylor_mul, taylor_C, htaylor, hprod, divX_C_mul, hdivX, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp

/-- **R.2.** If `y = x^ρ φ` solves `L y = 0` at `s > 0`, then `μ_0(s) = 0`. -/
theorem frobRedCoeff_zero_eq_zero (m : ℕ → ℝ → ℝ) (n : ℕ) (ρ : ℝ) {φ : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hφ : AnalyticAt ℝ φ s)
    (hsol : frobThetaOp m n (fun x ↦ x ^ ρ * φ x) s = 0) : frobRedCoeff m n ρ φ 0 s = 0 := by
  have h := frobThetaOp_rpow_mul_mul m n ρ hs hφ (analyticAt_const (v := (1 : ℝ)))
  simp only [mul_one] at h
  rw [hsol, Finset.sum_range_succ'] at h
  simp only [frobTheta_iterate_succ_const, mul_zero, Finset.sum_const_zero, zero_add,
    Function.iterate_zero, id_eq, mul_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Real.rpow_pos_of_pos hs ρ).ne'

/-- **Reduction of order.** If `y = x^ρ φ` solves `L y = 0` at `s > 0` (`L` of order `n + 1`),
then for `u` analytic at `s`:
`L (x^ρ φ u) (s) = s^ρ · (Σ_{k ≤ n} μ_{k+1} θ^k) (θ u) (s)`. -/
theorem frobThetaOp_rpow_mul_mul_of_solution (m : ℕ → ℝ → ℝ) (n : ℕ) (ρ : ℝ) {φ u : ℝ → ℝ}
    {s : ℝ} (hs : 0 < s) (hφ : AnalyticAt ℝ φ s) (hu : AnalyticAt ℝ u s)
    (hsol : frobThetaOp m (n + 1) (fun x ↦ x ^ ρ * φ x) s = 0) :
    frobThetaOp m (n + 1) (fun x ↦ x ^ ρ * (φ x * u x)) s =
      s ^ ρ * frobThetaOp (fun k ↦ frobRedCoeff m (n + 1) ρ φ (k + 1)) n (frobTheta u) s := by
  rw [frobThetaOp_rpow_mul_mul m (n + 1) ρ hs hφ hu, Finset.sum_range_succ',
    frobRedCoeff_zero_eq_zero m (n + 1) ρ hs hφ hsol, zero_mul, add_zero]
  rfl

end Ising3D
