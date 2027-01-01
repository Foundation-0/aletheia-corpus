import Ising.PaperII.Numerics.WalkRecursion.Moment

/-!
# Stage SawT: the recursion as it is run (step 8)

`evidence/compnote_2026_12_03/ANCHOR.md`, step 8. The recursion `sawT_Rt` truncates every
value with budget `r` to the degrees at most `r` in `z`, so that it only handles polynomials.

* `sawT_coeff_cut`, `sawT_cut_C_mul`: the truncation `sawT_cut`.
* `sawT_Rt_zero`, `sawT_Rt_succ`: the truncated recursion unfolded.
* `sawT_Rt_coeff`: `sawT_Rt r P d u ≡ sawT_R r P d u` modulo `z^{r+1}` (induction on `r` with
  the congruence lemma `sawT_step_congr_all` of `SawTStep.lean`).
* `sawT_Rt_coeff_of_lt`, `sawT_Rt_poly`, `sawT_Rt_eq_cut`: the value with budget `r` is a
  polynomial in `z` of degree at most `r`; it is the truncation of the exact value.
* `sawT_rhot_coeff`: the two densities agree through order `z^n`.
* `sawT_main_trunc`, `sawT_main_trunc_coeff`: **the main theorem for the recursion as run**,
  `q_m = -reflect_{3m} [z^m] sawT_rhot n` for `1 ≤ m ≤ n`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### The truncation -/

/-- The coefficients of a truncated series. -/
theorem sawT_coeff_cut (n k : ℕ) (f : (ℤ[X])⟦X⟧) :
    PowerSeries.coeff k (sawT_cut n f) = if k < n then PowerSeries.coeff k f else 0 := by
  rw [sawT_cut, Polynomial.coeff_coe, PowerSeries.coeff_trunc]

/-- Truncation commutes with multiplication by a constant of the series ring. -/
theorem sawT_cut_C_mul (n : ℕ) (a : ℤ[X]) (f : (ℤ[X])⟦X⟧) :
    sawT_cut n (PowerSeries.C a * f) = PowerSeries.C a * sawT_cut n f := by
  rw [sawT_cut, sawT_cut, PowerSeries.trunc_C_mul, Polynomial.coe_mul, Polynomial.coe_C]

/-! ### The truncated recursion -/

/-- Budget zero returns zero. -/
theorem sawT_Rt_zero (P : Finset Site) (d : Site → ℕ) (u : Site) : sawT_Rt 0 P d u = 0 := rfl

/-- Budget `r + 1` is one level of the recursion on top of budget `r`, truncated to the degrees
at most `r + 1`. -/
theorem sawT_Rt_succ (r : ℕ) (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_Rt (r + 1) P d u = sawT_cut (r + 2) (sawT_step (sawT_Rt r) P d u) := rfl

/-- **The recursion as run agrees with the exact recursion (step 8).** For all arguments,
`sawT_Rt r P d u` and `sawT_R r P d u` have the same coefficients of index at most `r`. -/
theorem sawT_Rt_coeff (r : ℕ) :
    ∀ (P : Finset Site) (d : Site → ℕ) (u : Site), ∀ k ≤ r,
      PowerSeries.coeff k (sawT_Rt r P d u) = PowerSeries.coeff k (sawT_R r P d u) := by
  induction r with
  | zero =>
    intro P d u k _
    rfl
  | succ r ih =>
    intro P d u k hk
    have hk' : k < r + 2 := by omega
    rw [sawT_Rt_succ, sawT_coeff_cut, sawT_R_succ]
    simp only [hk', ↓reduceIte]
    exact sawT_step_congr_all r _ _ ih P d u k hk

/-- The value of the truncated recursion with budget `r` has no coefficient of index above
`r`. -/
theorem sawT_Rt_coeff_of_lt (r : ℕ) (P : Finset Site) (d : Site → ℕ) (u : Site) (k : ℕ)
    (hk : r < k) : PowerSeries.coeff k (sawT_Rt r P d u) = 0 := by
  cases r with
  | zero => rw [sawT_Rt_zero, map_zero]
  | succ r =>
    have hk' : ¬k < r + 2 := by omega
    rw [sawT_Rt_succ, sawT_coeff_cut]
    simp only [hk', ↓reduceIte]

/-- The value of the truncated recursion with budget `r` is a polynomial in `z` of degree at
most `r` (with coefficients in `ℤ[Y]`). -/
theorem sawT_Rt_poly (r : ℕ) (P : Finset Site) (d : Site → ℕ) (u : Site) :
    ∃ p : (ℤ[X])[X], p.natDegree ≤ r ∧ sawT_Rt r P d u = ((p : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
  cases r with
  | zero => exact ⟨0, le_rfl, by rw [sawT_Rt_zero, Polynomial.coe_zero]⟩
  | succ r =>
    exact ⟨PowerSeries.trunc (r + 2) (sawT_step (sawT_Rt r) P d u),
      Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt _ (r + 1)), rfl⟩

/-- The value of the truncated recursion is the truncation of the exact value to the degrees at
most `r`. -/
theorem sawT_Rt_eq_cut (r : ℕ) (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_Rt r P d u = sawT_cut (r + 1) (sawT_R r P d u) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [sawT_coeff_cut]
  by_cases hk : k < r + 1
  · simp only [hk, ↓reduceIte]
    exact sawT_Rt_coeff r P d u k (by omega)
  · simp only [hk, ↓reduceIte]
    exact sawT_Rt_coeff_of_lt r P d u k (by omega)

/-! ### The density and the main theorem for the recursion as run -/

/-- The densities computed from the truncated and from the exact recursion with budget `n`
have the same coefficients of index at most `n`. -/
theorem sawT_rhot_coeff (n k : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff k (sawT_rhot n) = PowerSeries.coeff k (sawT_rho n) :=
  sawT_quot_congr n (sawT_Rt_coeff n ∅ (fun _ ↦ 0) 0) k hk

/-- **Main theorem for the recursion as run.** For `1 ≤ m ≤ n` the coefficient of `z^m` of the
density `sawT_rhot n`, computed from the truncated recursion with budget `n`, has `Y`-degree at
most `3m`, and the moment polynomial is `q_m = -reflect_{3m} [z^m] sawT_rhot n`, i.e.
`q_m(y) = -y^{3m} [z^m] ρ(z, 1/y)`. -/
theorem sawT_main_trunc (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (PowerSeries.coeff m (sawT_rhot n)).natDegree ≤ 3 * m ∧
      exAE_q m = -Polynomial.reflect (3 * m) (PowerSeries.coeff m (sawT_rhot n)) := by
  rw [sawT_rhot_coeff n m hmn]
  exact sawT_main n m hm hmn

/-- **Main theorem for the recursion as run, coefficient form.** For `1 ≤ m ≤ n` and
`k ≤ 3m`: `[y^k] q_m = -[Y^{3m-k}] [z^m] sawT_rhot n`. -/
theorem sawT_main_trunc_coeff (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (k : ℕ) (hk : k ≤ 3 * m) :
    (exAE_q m).coeff k = -(PowerSeries.coeff m (sawT_rhot n)).coeff (3 * m - k) := by
  rw [sawT_rhot_coeff n m hmn]
  exact sawT_main_coeff n m hm hmn k hk

end

end Ising3D
