import Ising.PaperII.Cubic.Lattices.Phi
import Ising.PaperII.Cubic.BoundaryRecursion.Definitions

/-!
# Exact finite-size cancellation and the product formula: definitions (stage AE)

Definitions of Section 5 of `manuscript/cubic_ising_ams.tex` (tex 899-1023). Throughout,
`P^□_L = cubAD_P L ∈ ℤ[t₁, t₂, t₃]` is the cube polynomial of stage AD, viewed in `ℚ[[t]]`
(`cubAE_Pser L`) or evaluated at a real point `t` (`cubAE_Pval L t`).

Formal objects (in `ℚ[[t₁, t₂, t₃]]`, or over any variable type for the generic ones):

* `cubAE_log P = log P = Σ_{r ≥ 1} (-1)^{r+1} (P - 1)^r / r` and `cubAE_exp U = Σ U^k / k!`
  (the formal logarithm and exponential of Section 1, as substitutions), and the formal power
  `cubAE_fpow P r = P^r = exp (r log P)` for `r ∈ ℚ` (tex 999-1000);
* `cubAE_logP L = log P^□_L`, the formal accelerated combination `cubAE_fhat L = f̂_L`
  (tex 899-907), the factors `cubAE_B0 = B₀` and `cubAE_T m = T_m` (tex 1001-1015), the series
  `cubAE_G3 = 𝒢₃ = exp Φ₃` (tex 1017-1019) and the partial products
  `cubAE_G3M M = B₀ ∏_{m < M} T_m` (tex 1037-1039).

Real objects (on `[0, 1]³`, where `P^□_L(t) ≥ 1`):

* `cubAE_fhatR L t = f̂_L(t)`, formed with real logarithms (tex 908-909);
* `cubAE_B0R t`, `cubAE_TR m t`, with positive real powers `x ^ (y : ℝ)` (tex 1016-1017);
* `cubAE_G3R t = 𝒢₃^r(t) = exp φ₃(t)` and the partial products `cubAE_G3MR M t`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### Generic formal logarithm, exponential and rational powers -/

/-- The formal logarithm `log P = log (1 + (P - 1)) = Σ_{r ≥ 1} (-1)^{r+1} (P - 1)^r / r` of a
multivariate series `P` with constant term `1` (Section 1, tex 72-78). -/
def cubAE_log {σ : Type*} (P : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  (PowerSeries.log ℚ).subst (P - 1)

/-- The formal exponential `exp U = Σ_{k ≥ 0} U^k / k!` of a multivariate series `U` with
constant term `0` (Section 1, tex 72-77). -/
def cubAE_exp {σ : Type*} (U : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  (PowerSeries.exp ℚ).subst U

/-- The formal power `P^r = exp (r log P)` of a formal unit `P` with constant term `1`, for
`r ∈ ℚ` (tex 999-1000). -/
def cubAE_fpow {σ : Type*} (P : MvPowerSeries σ ℚ) (r : ℚ) : MvPowerSeries σ ℚ :=
  cubAE_exp (r • cubAE_log P)

/-! ### Formal objects in `ℚ[[t₁, t₂, t₃]]` -/

/-- The cube polynomial `P^□_L(t)` (stage AD's `cubAD_P L`) as a formal series in
`ℚ[[t₁, t₂, t₃]]`. -/
def cubAE_Pser (L : ℕ) : MvPowerSeries (Fin 3) ℚ :=
  ((MvPolynomial.map (Int.castRingHom ℚ) (cubAD_P L) : MvPolynomial (Fin 3) ℚ) :
    MvPowerSeries (Fin 3) ℚ)

/-- The formal logarithm `log P^□_L(t)` in `ℚ[[t₁, t₂, t₃]]`. -/
def cubAE_logP (L : ℕ) : MvPowerSeries (Fin 3) ℚ :=
  cubAE_log (cubAE_Pser L)

/-- The formal accelerated combination (eq. `bulk:fhat-definition`, tex 899-907)
`f̂_L = (-8 log P^□_L + 14 log P^□_{2L} - 7 log P^□_{4L} + log P^□_{8L}) / (168 L³)`. -/
def cubAE_fhat (L : ℕ) : MvPowerSeries (Fin 3) ℚ :=
  (168 * (L : ℚ) ^ 3)⁻¹ • ((-8 : ℚ) • cubAE_logP L + (14 : ℚ) • cubAE_logP (2 * L) -
    (7 : ℚ) • cubAE_logP (4 * L) + cubAE_logP (8 * L))

/-- The initial factor (tex 1001-1006)
`B₀ = (P^□_8 (P^□_2)^{14} / ((P^□_4)^7 (P^□_1)^8))^{1/168}`. -/
def cubAE_B0 : MvPowerSeries (Fin 3) ℚ :=
  cubAE_fpow (cubAE_Pser 8 * cubAE_Pser 2 ^ 14 * (cubAE_Pser 4 ^ 7 * cubAE_Pser 1 ^ 8)⁻¹)
    (1 / 168)

/-- The product factor (eq. `bulk:product-factor`, tex 1007-1015), with `L = 2^m`:
`T_m = ((P^□_L)^{64} (P^□_{4L})^{70} P^□_{16L} / ((P^□_{2L})^{120} (P^□_{8L})^{15}))^{1/(1344 L³)}`.
-/
def cubAE_T (m : ℕ) : MvPowerSeries (Fin 3) ℚ :=
  cubAE_fpow (cubAE_Pser (2 ^ m) ^ 64 * cubAE_Pser (4 * 2 ^ m) ^ 70 * cubAE_Pser (16 * 2 ^ m) *
      (cubAE_Pser (2 * 2 ^ m) ^ 120 * cubAE_Pser (8 * 2 ^ m) ^ 15)⁻¹)
    (1 / (1344 * ((2 : ℚ) ^ m) ^ 3))

/-- The formal series `𝒢₃(t) = exp Φ₃(t)` in `ℚ[[t₁, t₂, t₃]]` (tex 1017-1019). -/
def cubAE_G3 : MvPowerSeries (Fin 3) ℚ :=
  cubAE_exp cubAB_Phi3

/-- The partial product `𝒢_{3,M} = B₀ ∏_{m=0}^{M-1} T_m` (tex 1037-1039). -/
def cubAE_G3M (M : ℕ) : MvPowerSeries (Fin 3) ℚ :=
  cubAE_B0 * ∏ m ∈ range M, cubAE_T m

/-! ### Real objects -/

/-- The value `P^□_L(t)` of the cube polynomial at a real point `t`. It is irreducible: with a
numeral `L` the elaborator otherwise unfolds the cube polynomial (unfold it with
`rw [cubAE_Pval]`). -/
@[irreducible] def cubAE_Pval (L : ℕ) (t : Fin 3 → ℝ) : ℝ :=
  MvPolynomial.aeval t (cubAD_P L)

/-- The real accelerated combination (tex 908-909)
`f̂_L(t) = (-8 log P^□_L(t) + 14 log P^□_{2L}(t) - 7 log P^□_{4L}(t) + log P^□_{8L}(t)) / (168 L³)`.
-/
def cubAE_fhatR (L : ℕ) (t : Fin 3 → ℝ) : ℝ :=
  (-8 * Real.log (cubAE_Pval L t) + 14 * Real.log (cubAE_Pval (2 * L) t) -
      7 * Real.log (cubAE_Pval (4 * L) t) + Real.log (cubAE_Pval (8 * L) t)) /
    (168 * (L : ℝ) ^ 3)

/-- The real initial factor `B₀(t) = (P^□_8 (P^□_2)^{14} / ((P^□_4)^7 (P^□_1)^8))^{1/168}`, a
positive real power on `[0, 1]³` (tex 1001-1006, 1016-1017). -/
def cubAE_B0R (t : Fin 3 → ℝ) : ℝ :=
  (cubAE_Pval 8 t * cubAE_Pval 2 t ^ 14 / (cubAE_Pval 4 t ^ 7 * cubAE_Pval 1 t ^ 8)) ^
    ((1 : ℝ) / 168)

/-- The real product factor `T_m(t)`, `L = 2^m`, a positive real power on `[0, 1]³`
(tex 1007-1017). -/
def cubAE_TR (m : ℕ) (t : Fin 3 → ℝ) : ℝ :=
  (cubAE_Pval (2 ^ m) t ^ 64 * cubAE_Pval (4 * 2 ^ m) t ^ 70 * cubAE_Pval (16 * 2 ^ m) t /
      (cubAE_Pval (2 * 2 ^ m) t ^ 120 * cubAE_Pval (8 * 2 ^ m) t ^ 15)) ^
    ((1 : ℝ) / (1344 * ((2 : ℝ) ^ m) ^ 3))

/-- The real function `𝒢₃^r(t) = exp φ₃(t)` (tex 1017-1020). -/
def cubAE_G3R (t : Fin 3 → ℝ) : ℝ :=
  Real.exp (cubAD_phi3 t)

/-- The real partial product `𝒢_{3,M}(t) = B₀(t) ∏_{m=0}^{M-1} T_m(t)` (tex 1035-1039). -/
def cubAE_G3MR (M : ℕ) (t : Fin 3 → ℝ) : ℝ :=
  cubAE_B0R t * ∏ m ∈ range M, cubAE_TR m t

end

end Ising3D
