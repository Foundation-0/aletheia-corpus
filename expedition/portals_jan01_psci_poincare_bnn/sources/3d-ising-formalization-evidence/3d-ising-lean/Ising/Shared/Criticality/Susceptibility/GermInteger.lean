import Ising.Shared.Lattice.Currents.SourceRecursion
import Ising.Shared.Analyticity.Pressure.LimitVitali
import Ising.Shared.Analysis.PowerSeries.LeibnizComplex

/-!
# Integrality of the Taylor coefficients of a quotient of integer polynomials

If `N, D ∈ ℤ[X]` and `D(0) = 1`, the Taylor coefficients at `0` of the function `N(z) / D(z)`
are integers (`suscGerm_taylorCoeff_int`): from `N = (N/D) · D` near `0` and the Leibniz rule,
`N_k = Σ_{i ≤ k} c_i D_{k-i}`, and `D_0 = 1` gives `c_k = N_k - Σ_{i < k} c_i D_{k-i}` — strong
induction. The source sums `W_G^A(v)` are values of the integer polynomials `suscGermPoly G A`,
and `suscGermPoly G ∅` has constant coefficient `1`.
-/

open scoped Polynomial

namespace Ising3D

/-- The source sum `W_G^A` as a polynomial with integer coefficients. -/
noncomputable def suscGermPoly (G : Finset Bond) (A : Finset Site) : ℤ[X] :=
  ∑ E ∈ G.powerset.filter (fun E ↦ oddSites E = A), Polynomial.X ^ E.card

/-- The source sum is the value of the integer polynomial `suscGermPoly`. -/
theorem suscGerm_poly_eval (G : Finset Bond) (A : Finset Site) (v : ℂ) :
    ((suscGermPoly G A).map (Int.castRingHom ℂ)).eval v = sourceSum G A v := by
  rw [suscGermPoly, sourceSum, Polynomial.map_sum, Polynomial.eval_finsetSum]
  simp

/-- The even-subgraph polynomial has constant coefficient `1` (the empty bond set). -/
theorem suscGerm_poly_coeff_zero (G : Finset Bond) : (suscGermPoly G ∅).coeff 0 = 1 := by
  rw [suscGermPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp
  · intro E _ hE
    rw [Polynomial.coeff_X_pow]
    have : 0 ≠ E.card := fun h ↦ hE (Finset.card_eq_zero.mp h.symm)
    simp only [this, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset G, by
      simp [oddSites, sitesOf]⟩) h

/-- The Taylor coefficients at `0` of a polynomial function are its coefficients. -/
theorem suscGerm_taylorCoeff_poly (N : ℂ[X]) (k : ℕ) :
    ottLimitTaylorCoeff (fun z ↦ N.eval z) k = N.coeff k := by
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [ottLimitTaylorCoeff, iteratedDeriv_polynomial_eval_complex]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, inv_mul_cancel_left₀ hk]

/-- Cauchy product: the Taylor coefficients at `0` of `f · D` for a function `f` holomorphic
near `0` and a polynomial `D`. -/
theorem suscGerm_taylorCoeff_mul_poly (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (D : ℂ[X]) (k : ℕ) :
    ottLimitTaylorCoeff (fun z ↦ f z * D.eval z) k =
      ∑ i ∈ Finset.range (k + 1), ottLimitTaylorCoeff f i * D.coeff (k - i) := by
  have hDk : ∀ j : ℕ, iteratedDeriv j (fun z ↦ D.eval z) 0 = j.factorial * D.coeff j := by
    intro j
    have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have := suscGerm_taylorCoeff_poly D j
    rw [ottLimitTaylorCoeff] at this
    rw [← this, mul_inv_cancel_left₀ hj]
  have h1 : ContDiffAt ℂ k f 0 := hf.contDiffAt
  have h2 : ContDiffAt ℂ k (fun z ↦ D.eval z) 0 :=
    ((AnalyticOnNhd.eval_polynomial D) 0 (Set.mem_univ 0)).contDiffAt
  rw [ottLimitTaylorCoeff, iteratedDeriv_fun_mul h1 h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e1 : (k.choose i : ℂ) * i.factorial * (k - i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hc : (k.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hik).ne'
  have hi' : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hki : ((k - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (k - i).factorial_ne_zero
  rw [hDk, ottLimitTaylorCoeff, ← e1]
  field_simp

/-- **Integrality.** If `N, D ∈ ℤ[X]` and `D` has constant coefficient `1`, then all the Taylor
coefficients at `0` of the function `z ↦ N(z) / D(z)` are integers. -/
theorem suscGerm_taylorCoeff_int (N D : ℤ[X]) (hD : D.coeff 0 = 1) (k : ℕ) :
    ∃ m : ℤ, ottLimitTaylorCoeff
      (fun z : ℂ ↦ (N.map (Int.castRingHom ℂ)).eval z / (D.map (Int.castRingHom ℂ)).eval z) k
        = m := by
  set Nc : ℂ[X] := N.map (Int.castRingHom ℂ) with hNc
  set Dc : ℂ[X] := D.map (Int.castRingHom ℂ) with hDc
  set f : ℂ → ℂ := fun z ↦ Nc.eval z / Dc.eval z with hf_def
  have hDc0 : Dc.coeff 0 = 1 := by simp [hDc, Polynomial.coeff_map, hD]
  have hD0 : Dc.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hDc0]
    exact one_ne_zero
  have hfa : AnalyticAt ℂ f 0 :=
    ((AnalyticOnNhd.eval_polynomial Nc) 0 (Set.mem_univ 0)).div
      ((AnalyticOnNhd.eval_polynomial Dc) 0 (Set.mem_univ 0)) hD0
  have hev : Filter.EventuallyEq (nhds 0) (fun z ↦ f z * Dc.eval z) fun z ↦ Nc.eval z := by
    filter_upwards [(Dc.continuous.continuousAt (x := 0)).eventually_ne hD0] with z hz
    exact div_mul_cancel₀ _ hz
  have hrel : ∀ n : ℕ, Nc.coeff n =
      ∑ i ∈ Finset.range (n + 1), ottLimitTaylorCoeff f i * Dc.coeff (n - i) := by
    intro n
    rw [← suscGerm_taylorCoeff_mul_poly f hfa Dc n, ← suscGerm_taylorCoeff_poly Nc n,
      ottLimitTaylorCoeff, ottLimitTaylorCoeff, hev.iteratedDeriv_eq]
  set S : Subring ℂ := (Int.castRingHom ℂ).range with hS
  suffices h : ∀ n : ℕ, ottLimitTaylorCoeff f n ∈ S by
    obtain ⟨m, hm⟩ := h k
    exact ⟨m, hm.symm⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := hrel n
    rw [Finset.sum_range_succ, Nat.sub_self, hDc0, mul_one] at h
    rw [eq_sub_of_add_eq' h.symm]
    refine S.sub_mem ⟨N.coeff n, by simp [hNc, Polynomial.coeff_map]⟩
      (S.sum_mem fun i hi ↦ S.mul_mem (ih i (Finset.mem_range.mp hi))
        ⟨D.coeff (n - i), by simp [hDc, Polynomial.coeff_map]⟩)

end Ising3D
