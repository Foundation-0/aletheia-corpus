import Ising.Shared.Theta.Series.Definitions
import Ising.Shared.Theta.Products.JtpModTwoMain

/-!
# Stage A1: the Jacobi triple product modulo two

Stage A1 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`): the one-variable
Jacobi triple product over `F₂`, for `0 ≤ c < b` (`thetaTower_jtp`).

The proof is in the files `JtpModTwoGauss` (Gaussian binomial coefficients, Rothe's identity),
`JtpModTwoFinite` (the finite Jacobi triple product) and `JtpModTwoMain` (passage to the limit),
which establish the signed identity
`Σ_{k ∈ ℤ} (-1)^k q^{b k² + c k} = ∏_{j ≥ 1} (1 - q^{2bj}) (1 - q^{b(2j-1)+c}) (1 - q^{b(2j-1)-c})`
over every commutative ring (`jtpModTwo_signed`, `jtpModTwo_coeff`) for the product
`jtpModTwoProd`, a copy of `thetaTowerProd` (`jtpModTwo_prod_eq_thetaTowerProd`); here the
statement is transported to `thetaTowerProd`.
-/

open PowerSeries

namespace Ising3D

/-- The coefficientwise product `jtpModTwoProd a = ∏_{n ≥ 1} (1 - qⁿ)^{a n}` of the files
`JtpModTwo…` is the product `thetaTowerProd a`. -/
theorem jtpModTwo_prod_eq_thetaTowerProd {R : Type*} [CommRing R] (a : ℕ → ℕ) :
    jtpModTwoProd (R := R) a = thetaTowerProd a := rfl

/-- **Jacobi triple product modulo two**, one-variable form needed here: for `0 ≤ c < b`,
`Σ_{k ∈ ℤ} q^{b k² + c k} = ∏_{j ≥ 1} (1 - q^{2bj}) (1 + q^{b(2j-1)+c}) (1 + q^{b(2j-1)-c})`
over `F₂` (for `c = 0` the two classes coincide and the factor is squared). Proved via the finite
`q`-binomial form (`jtpModTwo_finite`, `jtpModTwo_main`). -/
theorem thetaTower_jtp (b c : ℕ) (hcb : c < b) :
    (PowerSeries.mk fun e ↦
        (Nat.card {k : ℤ // (b : ℤ) * k ^ 2 + (c : ℤ) * k = (e : ℤ)} : ZMod 2)) =
      thetaTowerProd (fun m ↦ if m % (2 * b) = 0 then 1 else 0) *
        thetaTowerProd (fun m ↦ (if m % (2 * b) = b + c then 1 else 0) +
          (if m % (2 * b) = b - c then 1 else 0)) := by
  simp only [← jtpModTwo_prod_eq_thetaTowerProd]
  exact jtpModTwo_main b c hcb

end Ising3D
