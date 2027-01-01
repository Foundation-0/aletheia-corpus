import Ising.PaperII.Numerics.TreeBounds.NumericCheck03

/-!
# Order-34 speed-up S4: the numerical certificate `2 μ_m < P₅` for `m ≤ 34` (II.9)

Statements from the design of 17 December 2026
(`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`, `PLAN.md` section 3): a
sharper tree-graph bound on the moment polynomials whose coefficient bound shows that five CRT
primes suffice for the order-34 computation of the hand-off repository.

The proof is a kernel computation: the model and its soundness are in `BndNumericModel.lean`
(`bndN_mu_lt_of_checks`), the certificate in `BndNumericData.lean`, and the `decide +kernel`
checks in `BndNumericCheck01.lean` (`z = 1`), `BndNumericCheck02.lean` (`z = 2^128`) and
`BndNumericCheck03.lean` (base-`2^128` digits and the moment sums).
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

/-- The five largest core primes of the order-34 run. -/
def bnd_P5 : ℤ := 999999937 * 999999929 * 999999893 * 999999883 * 999999797

/-- **Numerical certificate** (`checks/q3`: `log₂ μ_34 = 148.030`, `log₂ bnd_P5 = 149.487`):
`2 μ_m < P_5` for `1 ≤ m ≤ 34`; it fails from `m = 35` (`log₂ μ_35 = 152.7`). A finite
computation (the coefficients of `Maj_m` are listed in `checks/maj_coeffs.txt`). -/
theorem bnd_mu_numeric (m : ℕ) (hm : 1 ≤ m) (h34 : m ≤ 34) : 2 * bnd_mu m < bnd_P5 := by
  have hm35 : m < 35 := by omega
  have hB : 0 < bndN_B := by unfold bndN_B; positivity
  have h := bndN_mu_lt_of_checks hB bndN_check1 bndN_checkB hm35 (bndN_check_S m hm35)
    (bndN_check_V m hm35) (bndN_check_mu m hm35)
  have e : ((bndN_P5x4 : ℕ) : ℚ) / 4 = ((bnd_P5 : ℤ) : ℚ) := by
    rw [bndN_P5x4, bnd_P5]; push_cast; ring
  rw [← e]
  exact h

end

end Ising3D
