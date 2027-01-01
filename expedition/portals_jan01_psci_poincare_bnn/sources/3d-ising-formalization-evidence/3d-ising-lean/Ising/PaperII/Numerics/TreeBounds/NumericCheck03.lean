import Ising.PaperII.Numerics.TreeBounds.NumericCheck02

/-!
# Order-34 speed-up S4: the digit check `2 μ_m < P₅` (II.9)

Kernel computation (`decide +kernel` on natural numbers), for every `m < 35`, with
`S_m = P_m(1)` and `V_m = P_m(B)` read from the certificate (`P_m = 2 Maj_m`, `B = 2^128`):
`S_m < B` (so the coefficients of `P_m` are the base-`B` digits of `V_m`), `V_m < B^35` (so
`P_m` has degree `< 35`), and `Σ_j digit_j(V_m) · 4 μ_j < 4 P₅`.
-/

set_option autoImplicit false

namespace Ising3D

/-- `S_m = [x^m] (B_L + B_H)` at `z = 1`, from the certificate. -/
def bndN_S (m : ℕ) : ℕ :=
  (bndN_evalL 1 bndN_certBL).getD m 0 + (bndN_evalL 1 bndN_certBH).getD m 0

/-- `V_m = [x^m] (B_L + B_H)` at `z = B`, from the certificate. -/
def bndN_V (m : ℕ) : ℕ := bndN_BL_B.getD m 0 + bndN_BH_B.getD m 0

/-- `S_m < B` for `m < 35`. -/
theorem bndN_check_S : ∀ m < 35, bndN_S m < bndN_B := by
  decide +kernel

/-- `V_m < B^35` for `m < 35`. -/
theorem bndN_check_V : ∀ m < 35, bndN_V m < bndN_B ^ 35 := by
  decide +kernel

/-- `Σ_j digit_j(V_m) · 4 μ_j < 4 P₅` for `m < 35`. -/
theorem bndN_check_mu : ∀ m < 35, bndN_muSum bndN_B (bndN_V m) < bndN_P5x4 := by
  decide +kernel

end Ising3D
