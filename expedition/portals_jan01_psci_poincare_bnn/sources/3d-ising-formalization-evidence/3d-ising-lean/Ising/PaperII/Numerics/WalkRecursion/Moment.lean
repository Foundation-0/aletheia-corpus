import Ising.PaperII.Numerics.WalkRecursion.Exact
import Ising.PaperII.Numerics.WalkRecursion.Reflect

/-!
# Stage SawT: the recursion computes the moment polynomials `q_m` (steps 6 and 7)

`evidence/compnote_2026_12_03/ANCHOR.md`, steps 6 and 7: the main theorem for the exact
recursion.

* `sawT_rho_reflect`: for `m ≤ n` and every finite `V ⊇ ball(0, n - 1)`,
  `[t^m] Q_{V,0}^mag/Q_V^mag = reflect_{3m} [z^m] sawT_rho n`, and `deg [z^m] sawT_rho n ≤ 3m`
  (exactness `sawT_rho_coeff` and the change of variables `sawT_rooted_reflect`).
* `sawT_main` (**main theorem**): for `1 ≤ m ≤ n`,
  `q_m = -reflect_{3m} [z^m] sawT_rho n`, i.e. `q_m(y) = -y^{3m} [z^m] ρ(z, 1/y)`, by the
  kernel-checked rooted ball formula `exAH_main_J34` applied to the ball of radius `n - 1`.
* `sawT_main_coeff`: the coefficient form `[y^k] q_m = -[Y^{3m-k}] [z^m] sawT_rho n`,
  `k ≤ 3m`.

Nothing is evaluated: all statements are universally quantified.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-- **The density in the paper's variables.** For `m ≤ n` and every finite `V` containing the
ball of radius `n - 1` about the origin, the coefficient of `z^m` of `sawT_rho n` has degree
at most `3m`, and its reflection is the coefficient of `t^m` of the paper's rooted quotient
`Q_{V,0}^mag/Q_V^mag`. -/
theorem sawT_rho_reflect (n m : ℕ) (hmn : m ≤ n) (V : Finset Site)
    (hV : exAH_ball 0 (n - 1) ⊆ V) :
    (PowerSeries.coeff m (sawT_rho n)).natDegree ≤ 3 * m ∧
      PowerSeries.coeff m (((exAH_QVo V 0 : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) *
          PowerSeries.invOfUnit ((exAH_QV V : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) 1) =
        Polynomial.reflect (3 * m) (PowerSeries.coeff m (sawT_rho n)) := by
  obtain ⟨hb, hr⟩ := sawT_rooted_reflect V 0
  rw [sawT_rho_coeff n V hV m hmn, hr, sawT_coeff_refl]
  exact ⟨hb m, rfl⟩

/-- **Main theorem: the self-avoiding-walk tree recursion computes the moment polynomials.**
For `1 ≤ m ≤ n` the coefficient of `z^m` of the density `sawT_rho n = R/(1 + R)`,
`R = sawT_R n ∅ 0 0`, is a polynomial in `Y` of degree at most `3m`, and
`q_m(y) = -y^{3m} [z^m] ρ(z, 1/y)`: the moment polynomial `exAE_q m` of (ons:local-moment) is
minus the reflection `Y^k ↦ y^{3m-k}` of that coefficient. One run with budget `n` gives all
`q_m`, `1 ≤ m ≤ n`. -/
theorem sawT_main (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (PowerSeries.coeff m (sawT_rho n)).natDegree ≤ 3 * m ∧
      exAE_q m = -Polynomial.reflect (3 * m) (PowerSeries.coeff m (sawT_rho n)) := by
  obtain ⟨hdeg, hrefl⟩ := sawT_rho_reflect n m hmn (exAH_ball 0 (n - 1)) subset_rfl
  refine ⟨hdeg, ?_⟩
  rw [← hrefl]
  exact (exAH_main_J34.2.1 n m hm hmn (exAH_ball 0 (n - 1)) 0 subset_rfl).symm

/-- **Main theorem, coefficient form.** For `1 ≤ m ≤ n` and `k ≤ 3m`:
`[y^k] q_m = -[Y^{3m-k}] [z^m] sawT_rho n`. -/
theorem sawT_main_coeff (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (k : ℕ) (hk : k ≤ 3 * m) :
    (exAE_q m).coeff k = -(PowerSeries.coeff m (sawT_rho n)).coeff (3 * m - k) := by
  rw [(sawT_main n m hm hmn).2, Polynomial.coeff_neg, Polynomial.coeff_reflect,
    Polynomial.revAt_le hk]

end

end Ising3D
