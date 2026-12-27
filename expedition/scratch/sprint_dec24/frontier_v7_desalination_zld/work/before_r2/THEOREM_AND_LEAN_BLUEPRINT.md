# Second-law theorems for pressure-driven brine concentration, and a Lean 4 plan

Status key: **[sym]** reduced to zero by exact algebra in `second_law_icp_theory.py`; **[rat]** exact rational evaluation; **[num]** checked on computed profiles; **[paper]** proof written here only. None of the Lean code below has been compiled.

## Notation
`J` water volume flux, `Js` salt flux (mol), `q = Js/J`, `P` transmembrane pressure, `pi` osmotic pressure, `A_w, B` membrane permeabilities, `K = S/D` support resistance, `k` film coefficient, `Vs` partial molar volume of salt, `mu_s` salt potential. Isothermal at `T0`, constant partial molar volumes.

## Theorem 1 (exact entropy ledger)
For an isothermal network of modules, mixers, pumps (efficiency `eta_p`) and pressure exchangers (recovered fraction `eta_E`) whose feeds and products are at ambient pressure, with machine electricity `W = (H - eta_E X)/eta_p` (`H` work given to fluid, `X` hydraulic energy let down):

`W - DeltaG = (1-eta_p) W + (1-eta_E) X + sum_mixers T0 S_gen + int (2 w_f) dA + int sigma dA`

`sigma = J (P - pi_f + pi_s) + Js (Vs P + mu_f - mu_s)`, and `sigma` splits exactly into

| layer | term |
|---|---|
| active layer, water | `J^2/A_w` |
| active layer, salt back-diffusion | `Js (Vs P + mu_fm - mu_i)` |
| feed film (external polarization) | `J (pi_fm - pi_f) - Js (mu_fm - mu_f)` |
| porous support (internal polarization) | `J (pi_x - pi_i) - Js (mu_x - mu_i)` |
| sweep film | `J (pi_s - pi_x) - Js (mu_s - mu_x)` |

The first term separates into `Jbar^2 A/A_w` (finite flux) plus `int (J - Jbar)^2 dA / A_w` (non-uniform overpressure). For ideal solutions each transport layer dissipates `2RT J^2 int (c-q)^2/(c D) dx >= 0`. An MVR unit adds `(1-eta_c) W_m`, `rho h dT/T`, and `R T_e (-ln a_w)/M_w - Delta g`. *Proof.* First law over the network, `H - X = DeltaG + losses`, then telescoping. **[sym]**, closure **[num]**.

**Ideal limits.** With `x = 1/(1-R)`: one-stage RO needs `pi0 x`; `n` equal-ratio stages need `pi0 n (x^(1/n) - 1)/R`; batch needs `pi0 ln(x)/R = w_min`. Checked for n = 1, 2, 3, 5 and n to infinity. **[sym]**

## Theorem 2 (topology-free Pareto floor)
Take any collection of pressure-driven modules: any stage count, recycle ratio, taper or batch schedule. Let its total membrane area-time per m3 product be `A`, its transmembrane pressure at most `P` (absorb the factor `1 + Vs Js/J` into `P`), and the Gibbs energy it adds to its streams `G > 0`. Suppose the local loss obeys `sigma >= R J^2 + beta` everywhere with constants `R > 0`, `beta >= 0`. Put `G' = G + beta A` and `Phi = 4 R G' / (P^2 A)`. Then

1. `Phi <= 1`. If `4 R G' > P^2 A`, no network with these resources can do the duty.
2. Transmembrane work `W >= 2 G' / (1 + sqrt(1 - Phi))`, so the membrane efficiency satisfies `G/W <= (1 + sqrt(1 - Phi))/2`. At the area floor (`Phi = 1`, `beta = 0`) half the work is lost.
3. The bound is attained when `P`, `J`, `R` and `beta` are uniform.

*Proof.* Let `X = int J dA`. The energy balance and Cauchy-Schwarz give `P X >= W = G + int sigma >= G' + R X^2/A`. The quadratic `P X - R X^2/A - G'` must be non-negative, which gives (1) and `X >= X_- = (P A/2R)(1 - sqrt(1 - Phi))`. Since `W >= G' + R X^2/A` is increasing in `X`, `W >= G' + R X_-^2/A = P X_- = 2G'/(1 + sqrt(1-Phi))`. QED. Algebra **[sym]**, instances **[rat]**, inequality on every computed counterflow module **[num]**. Channel friction adds `2 w_f A` to `W`.

**Porous support.** For a van't Hoff solution the local loss satisfies the hypothesis with `R = 1/A_w + K pi_s theta (1 - q/c_i)^2`, `theta = (1 - e^-x)/x`, `x = J_max K`. **[paper]** Minimum area is therefore affine in `S`.

### Corollary 2a (when another stage helps)
`N` uniform stages share area `A`, each passes the same water volume `Q`, total lift `Lambda`.
- Reachable lift is `N P - N^2 R Q/A`. Stage `N+1` raises it **iff `2N + 1 < P A/(R Q)`**. The best real-valued count is `N* = P A/(2RQ)` and no count exceeds lift `P^2 A/(4RQ)`. Beyond `N*`, adding a stage *lowers* the highest brine concentration reachable.
- If stage pressures may float below `P`, hydraulic energy is `Lambda + N^2 R Q/A` per m3. Each extra stage *adds* `(2N+1) R Q/A`. The energy-optimal count at fixed area is the smallest feasible one. **[sym]**

These statements concern uniform stages at fixed total area. They do not cover the separate gain from flattening a non-uniform driving force inside a stage.

### Corollary 2b (inversion against MVR)
To first order in boiling-point rise (Clausius-Clapeyron), MVR work per volume is `(pi + Pi_dT)/eta_c` with `Pi_dT = rho h dT/T`: a fixed osmotic-pressure offset, about 242 bar at a 4 K approach. A membrane lift of efficiency `eps` with circulation overhead `lam` needs `(1+lam) pi/(eta_p eps)`. It loses to MVR **iff `eps < eps_c = (1+lam) eta_c pi / (eta_p (pi + Pi_dT))`**. Two regimes follow.
- `eps_c > 1/2`: by Theorem 2 loss to MVR is certain once `Phi > 4 eps_c (1 - eps_c)`, although the lift is still feasible (`Phi <= 1`).
- `eps_c <= 1/2`: at the floor design the lift never loses while feasible. The obstruction is infeasibility only.

At mean flux `J` the threshold in `S` is explicit (van't Hoff, `q = 0`):
`S* = -(D/J) ln(1 - [(1 - eps_c) P - J/A_w - pi_f (e^(J/k) - 1) - pi_s (1 - e^(-J/k))]/pi_s)`. **[sym]** for `eps_c`; `S*` values **[num]**.

## Theorem 3 (infinite area does not buy reversibility)
Write `b = B/(A_w pi)` and `kappa = A_w K pi` for a van't Hoff solution with wall osmotic pressure at most `pi`, support outlet osmotic pressure at least `pi`, and small `J K`. Then the loss per unit water satisfies

`r(J)/P >= (1 + kappa + b) j + b/j - 2b`, `j = J/(A_w P)`, hence `r/P >= 2 ( sqrt(b (1 + kappa + b)) - b )`,

with equality at `j = sqrt(b/(1 + kappa + b))`. When the support dominates (`kappa >> 1 >> b`) the floor is `2 sqrt(S B / D)`: water permeability drops out. *Proof.* `sigma/J >= J/A_w + K pi J + (B/J)(P - J/A_w)^2/pi`, using `ln y >= 1 - 1/y` for the salt term, then AM-GM. Algebra **[sym]**, local inequality **[paper]**.

So with `B > 0` neither high flux (support polarization) nor low flux (salt back-diffusion) is free, and lowering flux without limit makes the energy worse.

## Lean 4 plan (Mathlib, uncompiled)
```lean
theorem lift_feasible {P R A G X : ℝ} (hR : 0 < R) (hA : 0 < A)
    (h : G + R * X^2 / A ≤ P * X) : 4 * R * G ≤ P^2 * A := by
  sorry -- multiply by 4 R A, then sq_nonneg (2 * R * X - P * A)

theorem work_floor {P R A G X W s : ℝ} (hP : 0 < P) (hR : 0 < R) (hA : 0 < A) (hs : 0 ≤ s)
    (hs2 : s^2 = 1 - 4 * R * G / (P^2 * A)) (h1 : W ≤ P * X) (h2 : G + R * X^2 / A ≤ W) :
    2 * G ≤ W * (1 + s) := by
  sorry -- X ≥ (P A / 2R)(1 - s) from the factored quadratic, then monotonicity of X^2

theorem stage_iff {P R Q A : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hR : 0 < R) (N : ℕ) :
    N * P - N^2 * R * Q / A < (N+1) * P - (N+1)^2 * R * Q / A ↔ 2 * N + 1 < P * A / (R * Q) := by
  sorry -- field_simp; constructor <;> intro <;> nlinarith

theorem salt_support_floor {R β J : ℝ} (hR : 0 ≤ R) (hβ : 0 ≤ β) (hJ : 0 < J) :
    2 * Real.sqrt (R * β) ≤ R * J + β / J := by
  sorry -- sq_nonneg (Real.sqrt (R*J) - Real.sqrt (β/J)), Real.sqrt_mul
```
Order of work: (1) `lift_feasible`, `stage_iff`; (2) `work_floor`; (3) integral version of Theorem 2 with `MeasureTheory` and `inner_mul_le_norm_mul_norm`; (4) `salt_support_floor`; (5) `1 - exp (-x) ≥ x/(1+x)` and `log y ≥ 1 - 1/y` from `Real.add_one_le_exp`, to discharge the hypotheses of Theorem 3.
