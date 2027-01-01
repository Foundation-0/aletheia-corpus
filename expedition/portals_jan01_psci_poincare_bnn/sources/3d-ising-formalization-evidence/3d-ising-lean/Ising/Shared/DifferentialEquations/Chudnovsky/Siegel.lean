import Ising.Shared.DifferentialEquations.Chudnovsky.Definitions

/-!
# Chudnovsky's theorem over `ℚ`: the Siegel step

Construction of a type-II Padé approximant with small integer coefficients, by Siegel's lemma
(`Int.Matrix.exists_ne_zero_int_vec_norm_le`).
-/

open Polynomial

/- `‖·‖` on integer matrices is the sup norm of the entries, as in Mathlib's Siegel lemma. -/
attribute [local instance] Matrix.seminormedAddCommGroup

namespace Ising3D

/-- **Siegel step (A7).** Let `F : Fin n → ℚ⟦X⟧` (`n ≥ 1`) have integer coefficients below
`K = N + M`, bounded in absolute value by `A ≥ 1`, with `M ≥ 2` and `2 n M ≤ N`. Then there are
an integral `Q ≠ 0` of degree at most `N` with `|coeff_k Q| ≤ (N + 1) A`, and polynomials `P_i`
of degree at most `N`, with `X^K ∣ Q F_i - P_i` for all `i`.
Proof: Siegel's lemma for the `n (M - 1)` equations `coeff_k (Q F_i) = 0`, `N < k < N + M`, in
the `N + 1` unknown coefficients of `Q`; the exponent `n (M-1) / (N + 1 - n (M-1))` is at most
`1` because `2 n (M - 1) ≤ N + 1`, so the sup norm of the solution is at most
`(N + 1) · max 1 ‖A‖`. Put `P_i := trunc_{≤ N} (Q F_i)`. -/
theorem chud_siegel {n : ℕ} (hn : 0 < n) (F : Fin n → PowerSeries ℚ) (N M : ℕ) (hM : 2 ≤ M)
    (hNM : 2 * n * M ≤ N)
    (hF : ∀ i, ∀ k < N + M, ∃ z : ℤ, PowerSeries.coeff k (F i) = z)
    (A : ℝ) (hA : 1 ≤ A)
    (hFA : ∀ i, ∀ k < N + M, |((PowerSeries.coeff k (F i) : ℚ) : ℝ)| ≤ A) :
    ∃ Q : ℚ[X], Q ∈ chudIntPoly ∧ Q ≠ 0 ∧ Q.natDegree ≤ N ∧
      (∀ k, |((Q.coeff k : ℚ) : ℝ)| ≤ (N + 1) * A) ∧
      ∃ P : Fin n → ℚ[X], (∀ i, (P i).natDegree ≤ N) ∧ ChudPade F (N + M) Q P := by
  classical
  have hA0 : (0 : ℝ) ≤ A := le_trans zero_le_one hA
  -- integer coefficients of `F` below `N + M`
  have hz : ∀ i k, ∃ z : ℤ, k < N + M → PowerSeries.coeff k (F i) = z := fun i k ↦ by
    by_cases hk : k < N + M
    · obtain ⟨z, hz⟩ := hF i k hk
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose z hz using hz
  -- the linear system
  obtain ⟨Amat, hAmat⟩ : ∃ Amat : Matrix (Fin n × Fin (M - 1)) (Fin (N + 1)) ℤ,
      ∀ x j, Amat x j = z x.1 (N + 1 + (x.2 : ℕ) - (j : ℕ)) := ⟨fun x j ↦ _, fun _ _ ↦ rfl⟩
  have h2 : 2 * (n * (M - 1)) ≤ N :=
    le_trans (by nlinarith [Nat.sub_le M 1]) hNM
  have hpos : 0 < n * (M - 1) := Nat.mul_pos hn (by omega)
  obtain ⟨t, ht0, htA, htnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le Amat
    (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact hpos)
  simp only [Fintype.card_prod, Fintype.card_fin] at htnorm
  -- the norm of the matrix
  have hAnorm : ‖Amat‖ ≤ A := by
    rw [Matrix.norm_le_iff hA0]
    intro x j
    have hidx : N + 1 + (x.2 : ℕ) - (j : ℕ) < N + M := by
      have := x.2.isLt
      omega
    have h1 := hFA x.1 _ hidx
    rw [hz x.1 _ hidx] at h1
    rw [hAmat, Int.norm_eq_abs]
    exact_mod_cast h1
  -- the bound for the solution
  have htb : ∀ j, |((t j : ℤ) : ℝ)| ≤ (N + 1) * A := by
    intro j
    have h1 : ‖t j‖ ≤ ‖t‖ := norm_le_pi_norm t j
    rw [Int.norm_eq_abs] at h1
    refine h1.trans (htnorm.trans ?_)
    have hbase : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * max 1 ‖Amat‖ :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos N) (le_max_left _ _)
    have hlt : ((n * (M - 1) : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n * (M - 1) < N + 1)
    have hle : ((2 * (n * (M - 1)) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (n * (M - 1)) ≤ N + 1)
    have hexp : ((n * (M - 1) : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) - ((n * (M - 1) : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      push_cast at hle ⊢
      linarith
    calc (((N + 1 : ℕ) : ℝ) * max 1 ‖Amat‖) ^
          (((n * (M - 1) : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) - ((n * (M - 1) : ℕ) : ℝ)))
        ≤ (((N + 1 : ℕ) : ℝ) * max 1 ‖Amat‖) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase hexp
      _ = ((N + 1 : ℕ) : ℝ) * max 1 ‖Amat‖ := Real.rpow_one _
      _ ≤ (N + 1) * A := by
          push_cast
          exact mul_le_mul_of_nonneg_left (max_le hA hAnorm) (by positivity)
  -- the coefficient sequence and the polynomial `Q`
  obtain ⟨tt, htt⟩ : ∃ tt : ℕ → ℤ, ∀ k, tt k = if h : k < N + 1 then t ⟨k, h⟩ else 0 :=
    ⟨fun k ↦ _, fun _ ↦ rfl⟩
  have htt1 : ∀ j : Fin (N + 1), tt (j : ℕ) = t j := fun j ↦ by
    rw [htt]
    simp only [j.isLt, ↓reduceDIte, Fin.eta]
  have htt0 : ∀ k, N + 1 ≤ k → tt k = 0 := fun k hk ↦ by
    rw [htt]
    simp only [show ¬ k < N + 1 by omega, ↓reduceDIte]
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℚ[X], Q = ∑ k ∈ Finset.range (N + 1), monomial k ((tt k : ℤ) : ℚ) :=
    ⟨_, rfl⟩
  have hQcoeff : ∀ k, Q.coeff k = ((tt k : ℤ) : ℚ) := by
    intro k
    rw [hQdef, finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [htt0 k (by omega), Int.cast_zero]
  refine ⟨Q, (chudIntPoly_mem_iff Q).mpr fun k ↦ ⟨tt k, hQcoeff k⟩, ?_, ?_, ?_,
    fun i ↦ PowerSeries.trunc (N + 1) (Q • F i), fun i ↦ ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp ht0
    intro hQ0
    apply hj
    have := hQcoeff (j : ℕ)
    rw [hQ0, coeff_zero, htt1] at this
    exact_mod_cast this.symm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hQcoeff, htt0 k (by omega), Int.cast_zero]
  · intro k
    rw [hQcoeff]
    by_cases hk : k < N + 1
    · have := htb ⟨k, hk⟩
      rw [← htt1 ⟨k, hk⟩] at this
      exact_mod_cast this
    · rw [htt0 k (by omega)]
      simp only [Int.cast_zero, Rat.cast_zero, abs_zero]
      positivity
  · exact Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _)
  · rw [chudPade_iff_coeff]
    intro i k hk
    rw [PowerSeries.coeff_trunc]
    split_ifs with hkN
    · rfl
    · -- the equation number `r = k - (N + 1)` of the system
      have hr : k - (N + 1) < M - 1 := by omega
      have heq := congrFun htA (i, ⟨k - (N + 1), hr⟩)
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at heq
      have heq' : ∑ p ∈ Finset.range (N + 1), z i (k - p) * tt p = 0 := by
        rw [← heq, ← Fin.sum_univ_eq_sum_range (fun p ↦ z i (k - p) * tt p) (N + 1)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hAmat, htt1]
        have := j.isLt
        simp only
        rw [show N + 1 + (k - (N + 1)) - (j : ℕ) = k - (j : ℕ) by omega]
      rw [chud_coeff_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsub : ∑ p ∈ Finset.range (N + 1), Q.coeff p * PowerSeries.coeff (k - p) (F i) =
          ∑ p ∈ Finset.range k.succ, Q.coeff p * PowerSeries.coeff (k - p) (F i) := by
        refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun p _ hp ↦ ?_
        rw [Finset.mem_range, not_lt] at hp
        rw [hQcoeff, htt0 p hp, Int.cast_zero, zero_mul]
      rw [← hsub]
      have hcast := congrArg (Int.cast : ℤ → ℚ) heq'
      rw [Int.cast_sum, Int.cast_zero] at hcast
      rw [← hcast]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hQcoeff, hz i (k - p) (by omega), Int.cast_mul, mul_comm]

end Ising3D
