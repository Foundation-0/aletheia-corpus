import Ising.Shared.Foundations.Prelude

/-!
# Constant terms of rational functions and P-recursive sequences: definitions

Setting for the elementary form of Lipshitz's theorem ("the constant term of a rational function
is D-finite") used for the fixed-`(r, k)` tower.

* `ctLaurent K ι` is the ring `K[v_i^{±1} : i ∈ ι]` of Laurent polynomials.
* `ctSeries K ι σ` is the ring `E = K[v^{±1}]⟦x_s : s ∈ σ⟧` of power series in the variables
  `x_s` whose coefficients are Laurent polynomials in `v`.
* `ctCoeff H s m` is the coefficient of `x^s v^m` in `H`; `ctConstTerm H` is the coefficientwise
  constant term `CT_v H ∈ K⟦x⟧`.
* `ctBox d B` is the finite-dimensional space of the `H ∈ E` supported on monomials `x^s v^m`
  with `s ≤ d` and `|m| ≤ B` in every coordinate.
* `ctPair h k` is the exponent of `y^h u^k` when `σ = Fin 2` (`y = x_0`, `u = x_1`).
* `IsPRecursive a` says that `a : ℕ → K` satisfies a non-trivial linear recurrence with
  polynomial coefficients, valid for every index.
-/

noncomputable section

open scoped Polynomial

namespace Ising3D

/-- The ring `K[v_i^{±1} : i ∈ ι]` of Laurent polynomials in the variables `v_i` over `K`:
the monomial `v^m`, `m : ι → ℤ`, is `AddMonoidAlgebra.single m 1`. -/
abbrev ctLaurent (K ι : Type*) [Semiring K] : Type _ := AddMonoidAlgebra K (ι → ℤ)

/-- The ring `E = K[v^{±1}]⟦x_s : s ∈ σ⟧` of power series in the variables `x_s` with
Laurent-polynomial coefficients. -/
abbrev ctSeries (K ι σ : Type*) [Semiring K] : Type _ := MvPowerSeries σ (ctLaurent K ι)

section coeff

variable {K ι σ : Type*} [Semiring K]

/-- The coefficient of `x^s v^m` in `H ∈ K[v^{±1}]⟦x⟧`. -/
def ctCoeff (H : ctSeries K ι σ) (s : σ →₀ ℕ) (m : ι → ℤ) : K :=
  (MvPowerSeries.coeff s H).coeff m

/-- The coefficientwise constant term `CT_v H ∈ K⟦x⟧` of `H ∈ K[v^{±1}]⟦x⟧`. -/
def ctConstTerm (H : ctSeries K ι σ) : MvPowerSeries σ K := fun s ↦ ctCoeff H s 0

/-- The exponent of the monomial `y^h u^k` in two power-series variables `y = x_0`, `u = x_1`. -/
def ctPair (h k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 h + Finsupp.single 1 k

end coeff

/-- The `K`-subspace of `E = K[v^{±1}]⟦x⟧` of the elements supported in the box
`{x^s v^m : s_x ≤ d for all x, |m_i| ≤ B for all i}`.  It is finite-dimensional when `σ` and `ι`
are finite. -/
def ctBox {K ι σ : Type*} [CommSemiring K] (d B : ℕ) : Submodule K (ctSeries K ι σ) where
  carrier := {H | ∀ s m, ctCoeff H s m ≠ 0 → (∀ x, s x ≤ d) ∧ ∀ i, |m i| ≤ (B : ℤ)}
  add_mem' := by
    intro F G hF hG s m h
    by_cases h1 : ctCoeff F s m = 0
    · refine hG s m fun h2 ↦ h ?_
      simp only [ctCoeff, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h1 h2 ⊢
      rw [h1, h2, add_zero]
    · exact hF s m h1
  zero_mem' := by
    intro s m h
    exact absurd (by simp [ctCoeff]) h
  smul_mem' := by
    intro c F hF s m h
    refine hF s m fun h1 ↦ h ?_
    simp only [ctCoeff] at h1 ⊢
    change ((c • MvPowerSeries.coeff s F : ctLaurent K ι)).coeff m = 0
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, h1, smul_zero]

/-- A sequence `a : ℕ → K` is *P-recursive* if it satisfies a non-trivial linear recurrence
`∑_{i ≤ d} c_i(n) a(n + i) = 0`, valid for all `n`, with polynomial coefficients `c_i ∈ K[X]`
not all zero. -/
def IsPRecursive {K : Type*} [CommSemiring K] (a : ℕ → K) : Prop :=
  ∃ (d : ℕ) (c : Fin (d + 1) → K[X]), c ≠ 0 ∧
    ∀ n : ℕ, ∑ i : Fin (d + 1), (c i).eval (n : K) * a (n + i) = 0

end Ising3D
