import Ising.Shared.DifferentialEquations.Chudnovsky.Recursion

/-!
# Chudnovsky's theorem over `ℚ`: the companion system of a scalar operator

For `L = Σ_{i ≤ n} c i ∂^i` and `f := (P, P', …, P^{(n-1)})`:

* `chudCompanion c n` — the matrix `B` with `B_{i,i+1} = c n` (`i ≤ n - 2`) and
  `B_{n-1,j} = -c j`, so that `L P = 0` reads `(c n) f' = B f` (`chud_companion_ode`);
* `chud_companion_indep` — minimality of the order gives independence of `f` over `ℚ[X]`;
* `chud_ackRemU_eq_chudH` — the remainder polynomials `ackRemU` are row `0` of `chudH`;
* `chud_ackRemU_map` — `ackRemU` commutes with the base change `ℤ → ℚ`.
-/

open Polynomial Matrix

namespace Ising3D

/-- The companion matrix `B` (times `T = c n`) of `L = Σ_{i ≤ n} c i ∂^i`:
`B_{i,j} = [i + 1 = j] c n - [i + 1 = n] c j`. -/
noncomputable def chudCompanion (c : ℕ → ℚ[X]) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun i j ↦
    (if (i : ℕ) + 1 = (j : ℕ) then c n else 0) - (if (i : ℕ) + 1 = n then c (j : ℕ) else 0)

/-- Entries of the companion matrix. -/
theorem chudCompanion_apply (c : ℕ → ℚ[X]) (n : ℕ) (i j : Fin n) :
    chudCompanion c n i j =
      (if (i : ℕ) + 1 = (j : ℕ) then c n else 0) - (if (i : ℕ) + 1 = n then c (j : ℕ) else 0) :=
  rfl

/-- **Companion system (A0 (i)).** If `Σ_{i ≤ n} c i • P^{(i)} = 0` then the vector
`f = (P, …, P^{(n-1)})` satisfies `(c n) f_i' = Σ_j B_ij f_j` with `B = chudCompanion c n`. -/
theorem chud_companion_ode (P : PowerSeries ℚ) (c : ℕ → ℚ[X]) (n : ℕ)
    (hann : ∑ i ∈ Finset.range (n + 1),
      c i • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P = 0) (i : Fin n) :
    c n • PowerSeries.derivative
        ((fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[(i : ℕ)] P) =
      ∑ j : Fin n, chudCompanion c n i j •
        (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[(j : ℕ)] P := by
  rw [← chud_iterate_derivative_succ]
  simp only [chudCompanion_apply, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul]
  by_cases hi : (i : ℕ) + 1 = n
  · have h1 : ∀ j : Fin n, ¬ n = (j : ℕ) := fun j hj ↦ by
      have := j.isLt
      omega
    simp only [hi, h1, ↓reduceIte, Finset.sum_const_zero, zero_sub]
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ c j • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[j] P) n] at hann
    exact eq_neg_of_add_eq_zero_right hann
  · have hlt : (i : ℕ) + 1 < n := by
      have := i.isLt
      omega
    simp only [hi, ↓reduceIte, Finset.sum_const_zero, sub_zero]
    rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hlt⟩ : Fin n)]
    · simp
    · intro j _ hj
      have : ¬ (i : ℕ) + 1 = (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp only [this, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **Independence from minimality (A0 (ii)).** If no nonzero operator of order `< n` over
`ℚ[X]` annihilates `P`, then `P, P', …, P^{(n-1)}` are linearly independent over `ℚ[X]`. -/
theorem chud_companion_indep (P : PowerSeries ℚ) (n : ℕ)
    (hmin : ∀ l : ℕ → ℚ[X], ∑ i ∈ Finset.range n, l i •
      (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P = 0 → ∀ i < n, l i = 0)
    (l : Fin n → ℚ[X])
    (h : ∑ i, l i • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[(i : ℕ)] P = 0) :
    l = 0 := by
  have key := hmin (fun i ↦ if hi : i < n then l ⟨i, hi⟩ else 0) (by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (if hi : i < n then l ⟨i, hi⟩ else 0) •
      (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) n]
    simpa using h)
  funext i
  simpa using key i i.isLt

/-- **Row `0` of `H_m` (A0 (iv)).** For the companion system of `L = Σ_{i ≤ n} c i ∂^i`
(`n ≥ 1`), `u_{m,i} = (H_m)_{0,i}` for all `m` and `i < n`. -/
theorem chud_ackRemU_eq_chudH (c : ℕ → ℚ[X]) (n : ℕ) (hn : 0 < n) (m i : ℕ) (hi : i < n) :
    ackRemU c n m i = chudH (c n) (chudCompanion c n) m ⟨0, hn⟩ ⟨i, hi⟩ := by
  induction m generalizing i with
  | zero =>
    rw [ackRemU, chudH_zero, Matrix.one_apply]
    simp only [Fin.mk.injEq]
    by_cases h : i = 0
    · simp [h]
    · simp [h, Ne.symm h]
  | succ m ih =>
    rw [ackRemU, chudH_succ_apply, ih i hi, ih (n - 1) (by omega)]
    simp only [chudCompanion_apply, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
    have h2 : ∑ k : Fin n, (if (k : ℕ) + 1 = n then
        chudH (c n) (chudCompanion c n) m ⟨0, hn⟩ k * c i else 0) =
        c i * chudH (c n) (chudCompanion c n) m ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · have : n - 1 + 1 = n := by omega
        simp only [this, ↓reduceIte]
        ring
      · intro k _ hk
        have : ¬ (k : ℕ) + 1 = n := fun h ↦ hk (Fin.ext (by simp only; omega))
        simp only [this, ↓reduceIte]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h1 : ∑ k : Fin n, (if (k : ℕ) + 1 = i then
        chudH (c n) (chudCompanion c n) m ⟨0, hn⟩ k * c n else 0) =
        if i = 0 then 0 else c n * ackRemU c n m (i - 1) := by
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte]
        rw [ih (i - 1) (by omega), Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin n)]
        · have : i - 1 + 1 = i := by omega
          simp only [this, ↓reduceIte]
          ring
        · intro k _ hk
          have : ¬ (k : ℕ) + 1 = i := fun h ↦ hk (Fin.ext (by simp only; omega))
          simp only [this, ↓reduceIte]
        · intro h
          exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    ring

/-- The remainder polynomials `ackRemU` commute with the base change `ℤ → ℚ`. -/
theorem chud_ackRemU_map (c : ℕ → ℤ[X]) (n m i : ℕ) :
    (ackRemU c n m i).map (Int.castRingHom ℚ) =
      ackRemU (fun k ↦ (c k).map (Int.castRingHom ℚ)) n m i := by
  induction m generalizing i with
  | zero =>
    rw [ackRemU, ackRemU]
    split_ifs <;> simp
  | succ m ih =>
    rw [ackRemU, ackRemU, ← ih, ← ih, ← ih]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, derivative_map,
      Polynomial.map_natCast]
    split_ifs <;> simp

end Ising3D
