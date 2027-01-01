import Ising.PaperII.Moments.Recovery.Recovery

/-!
# Is there a closed form for the moment coefficients `b_{n,k}`? Definitions (stage ExAR)

`cubic_ising_onsager.tex` writes the zero-field pressure through the residues
`b_{n,k} = [y^k] B_n(y) mod 2^{9n}` of the moment polynomials `B_n` (eqs. (ons:residues),
(ons:series)). The question studied in the files `ExAR*`, `ExAS*`, `ExAT*`, `ExAU*` is whether
the integer array `a(n, k) = [y^k] B_n` has a closed form, that is, a general term that is not
a sum over lattice configurations.

Reading fixed here: "has a closed form" is formalised as *holonomic* — the generating function
`A(s, y) = Σ_{n,k} a(n,k) s^n y^k` is D-finite in each variable (a nontrivial linear
differential equation with polynomial coefficients in `∂_s` and one in `∂_y`). This is the
class of P-recursive double sequences; it contains every finite sum of products of binomial
coefficients, factorials and powers (hypergeometric sums). Other readings considered, and why
they were not chosen, are in `evidence/closedform_2026_12_02/ANCHOR.md`.

Variables: in every two-variable series of these files the variable `0` carries the index `n`
(the variable `s`, or `σ`, `ζ`) and the variable `1` is `y` (index `k`), so that the library
notions `lowT_SatisfiesADEu`, `lowT_SatisfiesADEuOrd` are differential equations in `y`.
-/

set_option autoImplicit false

namespace Ising3D

/-- The integer array `a(n, k) = [y^k] B_n(y)`: the coefficients of the moment polynomials. Its
residues modulo `2^{9n}` are the `b_{n,k}` of the paper, and the balanced residue recovers it
(`exAR_arr_bal`). The row `n = 0` is zero (`exAE_B 0 = 0`); the paper uses `n ≥ 1`. -/
noncomputable def exAR_arr (n k : ℕ) : ℤ := (exAE_B n).coeff k

/-- The generating function `A(s, y) = Σ_{n,k} a(n,k) s^n y^k` of the array `[y^k] B_n`:
variable `0` is `s` (index `n`), variable `1` is `y` (index `k`). -/
noncomputable def exAR_gf : MvPowerSeries (Fin 2) ℂ :=
  fun e ↦ ((exAR_arr (e 0) (e 1) : ℤ) : ℂ)

/-- The generating function `Ã(σ, y) = Σ_{n,k} [y^k] C_n · σ^n y^k` of the polynomials
`C_n = (1 - y)^n B_n`: variable `0` is `σ`, variable `1` is `y`. Formally
`Ã(σ, y) = A((1 - y) σ, y)`. -/
noncomputable def exAR_Cgf : MvPowerSeries (Fin 2) ℂ :=
  fun e ↦ (((exAE_C (e 0)).coeff (e 1) : ℤ) : ℂ)

/-- `F` is D-finite in the variable `i`: it satisfies a linear differential equation
`Σ_{j ≤ r} p_j ∂_i^j F = 0` whose coefficients `p_j` are polynomials in both variables, not all
zero. -/
def exAR_DFiniteIn (i : Fin 2) (F : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin (r + 1) → MvPolynomial (Fin 2) ℂ), p ≠ 0 ∧
    ∑ j : Fin (r + 1), (p j : MvPowerSeries (Fin 2) ℂ) *
      (⇑(MvPowerSeries.pderiv (R := ℂ) i))^[(j : ℕ)] F = 0

/-- `F` is holonomic (D-finite in two variables, in the sense of Lipshitz): it is D-finite in
each variable. The coefficient array of a holonomic series is a P-recursive double sequence;
this is the formal reading of "the array has a closed form". -/
def exAR_Holonomic (F : MvPowerSeries (Fin 2) ℂ) : Prop := ∀ i, exAR_DFiniteIn i F

/-- The paper's residues and the integer array: for `n ≥ 1` the balanced residue modulo
`2^{9n}` of `b_{n,k}` is `a(n, k) = [y^k] B_n`. -/
theorem exAR_arr_bal (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) = exAR_arr n k :=
  exAF_bal_val n hn k

end Ising3D
