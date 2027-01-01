import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.OpDefs

/-!
# André–Chudnovsky–Katz over `ℚ`, stage C: lowest Euler weights in the model

* `ackOpEval_ackSym_low`: if an operator `Y` has no component of Euler weight `< w₀` at `α` and
  a vector `v` of the model vanishes below `s`, then `Y v` vanishes below `s + w₀` and its value
  at `s + w₀` is `σ_{w₀}(Y)(x + s) · v_s`, with `σ` the symbol `ackSymbol`;
* `ackSymbol_eq_ackIndicialPolyK`: the symbol of weight `ord_α (c n) - n` of
  `Σ_{i ≤ n} c i ∂ ^ i` is its indicial polynomial at `α`;
* `ackSymbol_natDegree_lt`, `ackSymbol_natDegree_le`, `ackSymbol_coeff_top`: degree and top
  coefficient of a symbol;
* `ack_sum_descPochhammer_eq_zero`, `ackSymbol_ne_zero`: the falling factorials are linearly
  independent, so a symbol with a nonzero coefficient is nonzero;
* `ack_exists_lowest_weight`: a nonzero operator over a field has a lowest Euler weight.
-/

open Polynomial

namespace Ising3D

/-- **Lowest-weight formula.** Let `Y = Σ_{i < N} y i ∂ ^ i` have no component of Euler weight
`< w₀` at `α` (that is, `[(X - α) ^ a] (y i) = 0` whenever `a - i < w₀`), and let `v` vanish
below `s`. Then `Y v` vanishes below `s + w₀`, and
`(Y v)_{s + w₀} = σ_{w₀}(Y)(x + s) · v_s`. -/
theorem ackOpEval_ackSym_low {R : Type*} [CommRing R] (α : R) (y : ℕ → R[X]) (N : ℕ) (w₀ : ℤ)
    (hy : ∀ i < N, ∀ a : ℕ, (a : ℤ) - i < w₀ → (taylor α (y i)).coeff a = 0)
    (v : ℤ → R[X]) (s : ℤ) (hv : ∀ j < s, v j = 0) :
    (∀ j < s + w₀, (ackOpEval (ackSymX R α) (ackSymD R) y N v) j = 0) ∧
      (ackOpEval (ackSymX R α) (ackSymD R) y N v) (s + w₀) =
        (ackSymbol y N α w₀).comp (X + C ((s : ℤ) : R)) * v s := by
  constructor
  · intro j hj
    rw [ackOpEval_ackSym_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [sum_def]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : (a : ℤ) - i < w₀
    · rw [hy i (Finset.mem_range.mp hi) a ha, C_0, zero_mul]
    · rw [hv (j - a + i) (by omega), mul_zero, mul_zero]
  · rw [ackOpEval_ackSym_apply, ackSymbol, sum_comp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [sum_def]
    by_cases hwi : 0 ≤ w₀ + i
    · simp only [hwi, ↓reduceIte]
      rw [Finset.sum_eq_single (w₀ + i).toNat]
      · have h1 : s + w₀ - ((w₀ + i).toNat : ℤ) + i = s := by omega
        rw [h1, mul_comp, C_comp, mul_assoc]
      · intro a _ hne
        by_cases ha : (a : ℤ) - i < w₀
        · rw [hy i (Finset.mem_range.mp hi) a ha, C_0, zero_mul]
        · rw [hv (s + w₀ - a + i) (by omega), mul_zero, mul_zero]
      · intro hns
        rw [notMem_support_iff.mp hns, C_0, zero_mul]
    · simp only [hwi, ↓reduceIte]
      rw [zero_comp, zero_mul]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hv (s + w₀ - a + i) (by omega), mul_zero, mul_zero]

/-- The symbol of weight `ord_α (c n) - n` of `L = Σ_{i ≤ n} c i ∂ ^ i` is its indicial polynomial
at `α`. -/
theorem ackSymbol_eq_ackIndicialPolyK {k : Type*} [Field k] (c : ℕ → k[X]) (n : ℕ) (α : k) :
    ackSymbol c (n + 1) α (((c n).rootMultiplicity α : ℤ) - n) = ackIndicialPolyK c n α := by
  rw [ackSymbol, ackIndicialPolyK]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : n ≤ (c n).rootMultiplicity α + i
  · have h1 : (0 : ℤ) ≤ ((c n).rootMultiplicity α : ℤ) - n + i := by omega
    have h2 : (((c n).rootMultiplicity α : ℤ) - n + i).toNat =
        (c n).rootMultiplicity α + i - n := by
      omega
    simp only [h, h1, ↓reduceIte, h2, taylor_coeff]
  · have h1 : ¬ (0 : ℤ) ≤ ((c n).rootMultiplicity α : ℤ) - n + i := by omega
    simp only [h, h1, ↓reduceIte]

/-- The symbols of an operator of order `< N` have degree `< N`. -/
theorem ackSymbol_natDegree_lt {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    (y : ℕ → R[X]) (N : ℕ) (hN : 0 < N) (α : R) (w : ℤ) :
    (ackSymbol y N α w).natDegree < N := by
  rw [ackSymbol]
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := N - 1) _ _ fun i hi ↦ ?_) (by omega)
  have hi' : i ≤ N - 1 := by have := Finset.mem_range.mp hi; omega
  split_ifs
  · exact (natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree R i).le.trans hi')
  · simp

/-- The top coefficient of the symbol of an operator of order `≤ M`: the coefficient of `x ^ M` is
the coefficient of `(X - α) ^ (w + M)` in `y M` (zero if `w + M < 0`). -/
theorem ackSymbol_coeff_top {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    (y : ℕ → R[X]) (M : ℕ) (α : R) (w : ℤ) :
    (ackSymbol y (M + 1) α w).coeff M =
      if 0 ≤ w + M then (taylor α (y M)).coeff (w + M).toNat else 0 := by
  classical
  rw [ackSymbol, finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero]
  · have hmon : (descPochhammer R M).coeff M = 1 := by
      have h := (monic_descPochhammer R M).coeff_natDegree
      rwa [descPochhammer_natDegree] at h
    split_ifs <;> simp [coeff_C_mul, hmon]
  · intro i hi
    have hin : i < M := Finset.mem_range.mp hi
    split_ifs
    · have h0 : (descPochhammer R i).coeff M = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree])
      rw [coeff_C_mul, h0, mul_zero]
    · simp

/-- The falling factorials are linearly independent. -/
theorem ack_sum_descPochhammer_eq_zero {R : Type*} [CommRing R] [NoZeroDivisors R]
    [Nontrivial R] (a : ℕ → R) (M : ℕ)
    (h : ∑ i ∈ Finset.range M, C (a i) * descPochhammer R i = 0) : ∀ i < M, a i = 0 := by
  induction M with
  | zero => intro i hi; omega
  | succ M ih =>
    have hM : a M = 0 := by
      have h1 := congrArg (fun p : R[X] ↦ p.coeff M) h
      simp only [finsetSum_coeff, coeff_zero] at h1
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, coeff_C_mul] at h1
      · have hmon : (descPochhammer R M).coeff M = 1 := by
          have h2 := (monic_descPochhammer R M).coeff_natDegree
          rwa [descPochhammer_natDegree] at h2
        rwa [hmon, mul_one] at h1
      · intro i hi
        have h0 : (descPochhammer R i).coeff M = 0 :=
          coeff_eq_zero_of_natDegree_lt (by
            rw [descPochhammer_natDegree]; exact Finset.mem_range.mp hi)
        rw [coeff_C_mul, h0, mul_zero]
    rw [Finset.sum_range_succ, hM, C_0, zero_mul, add_zero] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
    · exact ih h i h1
    · exact hM

/-- A symbol with a nonzero coefficient is nonzero. -/
theorem ackSymbol_ne_zero {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    (y : ℕ → R[X]) (N : ℕ) (α : R) (w : ℤ) (i : ℕ) (hi : i < N) (hw : 0 ≤ w + i)
    (hc : (taylor α (y i)).coeff (w + i).toNat ≠ 0) : ackSymbol y N α w ≠ 0 := by
  intro h0
  have hrew : ackSymbol y N α w = ∑ i ∈ Finset.range N,
      C (if 0 ≤ w + i then (taylor α (y i)).coeff (w + i).toNat else 0) *
        descPochhammer R i := by
    rw [ackSymbol]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hrew] at h0
  have h1 := ack_sum_descPochhammer_eq_zero _ N h0 i hi
  simp only [hw, ↓reduceIte] at h1
  exact hc h1

/-- **Existence of the lowest Euler weight.** A nonzero operator over a field has a weight `w`
below which it has no component and whose symbol is nonzero. -/
theorem ack_exists_lowest_weight {k : Type*} [Field k] (y : ℕ → k[X]) (N : ℕ) (α : k)
    (h : ∃ i < N, y i ≠ 0) :
    ∃ w : ℤ, (∀ i < N, ∀ a : ℕ, (a : ℤ) - i < w → (taylor α (y i)).coeff a = 0) ∧
      ackSymbol y N α w ≠ 0 := by
  classical
  obtain ⟨i₁, hi₁, hy₁⟩ := h
  have hne : ((Finset.range N).filter fun i ↦ y i ≠ 0).Nonempty :=
    ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁, hy₁⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _
    (fun i ↦ ((y i).rootMultiplicity α : ℤ) - i) hne
  rw [Finset.mem_filter, Finset.mem_range] at hi₀
  refine ⟨((y i₀).rootMultiplicity α : ℤ) - i₀, fun i hi a ha ↦ ?_, ?_⟩
  · by_cases hyi : y i = 0
    · simp [hyi]
    · have h1 := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hyi⟩)
      rw [taylor_coeff]
      exact ack_eval_hasseDeriv_eq_zero_of_lt (y i) α a (by omega)
  · refine ackSymbol_ne_zero y N α _ i₀ hi₀.1 (by omega) ?_
    have h2 : (((y i₀).rootMultiplicity α : ℤ) - i₀ + i₀).toNat = (y i₀).rootMultiplicity α := by
      omega
    rw [h2, taylor_coeff]
    exact ack_eval_hasseDeriv_rootMultiplicity_ne_zero (y i₀) hi₀.2 α

/-- The symbols of an operator whose coefficients vanish above `D` have degree at most `D`. -/
theorem ackSymbol_natDegree_le {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    (y : ℕ → R[X]) (N : ℕ) (α : R) (w : ℤ) (D : ℕ) (hy : ∀ i, D < i → y i = 0) :
    (ackSymbol y N α w).natDegree ≤ D := by
  rw [ackSymbol]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  split_ifs
  · by_cases hi : D < i
    · simp [hy i hi]
    · exact (natDegree_C_mul_le _ _).trans
        ((descPochhammer_natDegree R i).le.trans (not_lt.mp hi))
  · simp

end Ising3D
