import Ising.PaperII.ClosedForms.Moments.Subst

/-!
# Stage ExAS (shared facts): normal forms of D-finiteness; the density itself

* `exAS_dfiniteIn_iff_range`: `exAR_DFiniteIn i F` with the coefficients indexed by `ℕ` and
  the sum over `Finset.range (r + 1)`;
* `exAS_dfiniteIn_lead`: a D-finite series satisfies an equation whose LEADING coefficient is
  nonzero (truncate the equation at its highest nonzero coefficient);
* `exAS_density_not_ADE`: the density `ρ` itself (`exAS_rho`, variable `0` is `ζ`, variable `1`
  is `y`) satisfies no algebraic differential equation in `y`, and is not D-finite in `y`.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### Normal forms -/

/-- D-finiteness with coefficients indexed by `ℕ`: `F` is D-finite in the variable `i` iff
there are `r` and polynomials `q_0, q_1, …`, with `q_j ≠ 0` for some `j ≤ r`, such that
`Σ_{j=0}^{r} q_j ∂_i^j F = 0`. -/
theorem exAS_dfiniteIn_iff_range (i : Fin 2) (F : MvPowerSeries (Fin 2) ℂ) :
    exAR_DFiniteIn i F ↔ ∃ (r : ℕ) (q : ℕ → MvPolynomial (Fin 2) ℂ),
      (∃ j : ℕ, j ≤ r ∧ q j ≠ 0) ∧
        ∑ j ∈ Finset.range (r + 1), (q j : MvPowerSeries (Fin 2) ℂ) *
          (⇑(MvPowerSeries.pderiv (R := ℂ) i))^[j] F = 0 := by
  constructor
  · rintro ⟨r, p, hp, hF⟩
    refine ⟨r, fun j ↦ if h : j < r + 1 then p ⟨j, h⟩ else 0, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      refine hp (funext fun j ↦ ?_)
      have h1 := hcon (j : ℕ) (Nat.lt_succ_iff.1 j.isLt)
      simp only [j.isLt, ↓reduceDIte, Fin.eta] at h1
      exact h1
    · rw [← Fin.sum_univ_eq_sum_range (fun j ↦
        ((if h : j < r + 1 then p ⟨j, h⟩ else 0 : MvPolynomial (Fin 2) ℂ) :
          MvPowerSeries (Fin 2) ℂ) * (⇑(MvPowerSeries.pderiv (R := ℂ) i))^[j] F) (r + 1),
        ← hF]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [j.isLt, ↓reduceDIte, Fin.eta]
  · rintro ⟨r, q, ⟨j, hj, hq⟩, hF⟩
    refine ⟨r, fun j ↦ q j, fun h0 ↦ hq (congrFun h0 ⟨j, by omega⟩), ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (q j : MvPowerSeries (Fin 2) ℂ) *
      (⇑(MvPowerSeries.pderiv (R := ℂ) i))^[j] F) (r + 1)]
    exact hF

/-- **Leading coefficient normal form.** A series that is D-finite in the variable `i`
satisfies an equation `Σ_{j ≤ r} p_j ∂_i^j F = 0` with polynomial coefficients and `p_r ≠ 0`. -/
theorem exAS_dfiniteIn_lead (i : Fin 2) (F : MvPowerSeries (Fin 2) ℂ)
    (h : exAR_DFiniteIn i F) :
    ∃ (r : ℕ) (p : Fin (r + 1) → MvPolynomial (Fin 2) ℂ), p (Fin.last r) ≠ 0 ∧
      ∑ j : Fin (r + 1), (p j : MvPowerSeries (Fin 2) ℂ) *
        (⇑(MvPowerSeries.pderiv (R := ℂ) i))^[(j : ℕ)] F = 0 := by
  classical
  obtain ⟨r, q, ⟨j, hj, hq⟩, hF⟩ := (exAS_dfiniteIn_iff_range i F).1 h
  have hmr : Nat.findGreatest (fun j ↦ q j ≠ 0) r ≤ r := Nat.findGreatest_le r
  have hqm : q (Nat.findGreatest (fun j ↦ q j ≠ 0) r) ≠ 0 :=
    Nat.findGreatest_spec (P := fun j ↦ q j ≠ 0) hj hq
  refine ⟨Nat.findGreatest (fun j ↦ q j ≠ 0) r, fun j ↦ q j, hqm, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (q j : MvPowerSeries (Fin 2) ℂ) *
    (⇑(MvPowerSeries.pderiv (R := ℂ) i))^[j] F) (Nat.findGreatest (fun j ↦ q j ≠ 0) r + 1),
    ← hF]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk2 ↦ ?_
  rw [Finset.mem_range] at hk hk2
  have hk0 : q k = 0 := by
    by_contra hne
    exact Nat.findGreatest_is_greatest (P := fun j ↦ q j ≠ 0) (n := r) (by omega) (by omega) hne
  rw [hk0, MvPolynomial.coe_zero, zero_mul]

/-! ### The density itself -/

/-- **The density satisfies no algebraic differential equation in `y`.** The down-spin density
`ρ(y, ζ)` of the model in a field, as the complex series `exAS_rho` (variable `0` is `ζ`,
variable `1` is `y`), satisfies no algebraic differential equation in `y` over `ℂ(ζ, y)`
(either derivative convention), and in particular no linear one: it is not D-finite in `y`.
Its coefficients `[y^m] ρ` are polynomials in `ζ` (support law) whose degrees `ℓ³` at
`m = 3ℓ²` (cube droplets, `ℓ` odd) are not bounded by a linear function of `m`. -/
theorem exAS_density_not_ADE :
    ¬ lowT_SatisfiesADEu exAS_rho ∧ ¬ lowT_SatisfiesADEuOrd exAS_rho ∧
      ¬ exAR_DFiniteIn 1 exAS_rho := by
  have h1 : ¬ lowT_SatisfiesADEu exAS_rho := by
    refine genDeg_not_ADEu_of_superlinear exAS_rho (fun m ↦ ⟨m ^ 3, fun a ha ↦ ?_⟩)
      (fun A ↦ ⟨(6 * A + 3) ^ 3, 3 * (6 * A + 3) ^ 2, ?_, ?_⟩)
    · have ha2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
      exact exAS_rho_coeff_eq_zero a m (Or.inr (by omega))
    · nlinarith [Nat.zero_le A, sq_nonneg A]
    · rw [exAS_rho_coeff]
      exact Int.cast_ne_zero.2 (exAS_cube_coeff_ne_zero (6 * A + 3) ⟨3 * A + 1, by ring⟩)
  have h2 : ¬ lowT_SatisfiesADEuOrd exAS_rho :=
    fun h ↦ h1 (lowT_ADEu_of_ADEuOrd exAS_rho h)
  exact ⟨h1, h2, fun h ↦ h2 (exAS_ADEuOrd_of_DFiniteIn h)⟩

end Ising3D
