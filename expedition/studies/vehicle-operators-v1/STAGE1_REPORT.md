# Stage-1 Verification Report: `EXP-VEHICLE-OPERATORS-V1`

- **Verdict:** `CONFIRMED`
- **Novelty Tier (`Law 4`):** `N0`
- **Compute & Spend Scope:** `$0.00` cloud spend, `CPU_ONLY_NO_ENERGY_OR_GPU_CLAIMS`
- **Preregistration SHA-256:** `prereg_vehicle_operators_v1.json` `2e8448c13246868acea890cc0b700853c6b6ec4fa192877dec527b4c25d8d614` | `PREREGISTRATION.md` `e7d4cbaf179d09a05e8cb4b3ddd9a1d71aed308b0df735ad6d5b5de9abb274ce`
- **Payload Canonical SHA-256:** `90c3665c4a7aa8db1b05a8832c8108c67183cef7eb43575e585a079cec7e6048`
- **Lean Verification Mode:** `LIVE_LEAN_LITERAL_EMPTY` (`lake build RC=0`, warnings=`0`, `leanchecker --fresh VehicleOperators RC=0`, literal `[]` axioms=`223/223`)

## 1. Kill-Gate Summary (`prereg_vehicle_operators_v1.json` Bound)

| Kill Gate | Result | Summary Metric |
|---|---|---|
| `KG-VO-1` (Pure-`Init` Lean `4.36.0`) | `PASS` | `223` total (`130` domain + `93` core), packages=`0` |
| `KG-VO-2` (Bench P1 Watt-Maxwell Routh-Hurwitz) | `PASS` | `K_crit=10`, damped tail=`0.0074272608`, crit `|Re(eig)|=5e-15`, freq err=`4e-10`, supercrit blowup=`95.939777x` |
| `KG-VO-3` (Bench P2 Inline-6 vs Inline-4 & MC) | `PASS` | I6 cancelled=`8e-16`, I4 `k=2` obstruction=`1.0`, Lanchester=`4e-15`, ES MSE gain=`4402.216753x` vs IID / `7045.676761x` vs I4 |
| `KG-VO-4` (Bench P3 Froude High-Bypass & Betz `16/27`) | `PASS` | Exact-Q `E(1)/E(128)=128/1`, empirical KL drop=`115.017888x`, Betz peak=`16/27` uniquely at `1/3` (`97` grid pts) |
| `KG-VO-5` (Bench P4 Clarke-Park + Cavitation + Metacentric) | `PASS` | Park dq leakage=`0.0` vs static `0.5` & desync `0.536869539234`; Had64 cavitation lift=`29.2493x`, 4-bit MSE gain=`7.749306x`; `GM>0` max=`1.0x` vs `GM<0` final=`57.8000675506x` |
| `KG-VO-6` (Exact-Q AST, Hygiene & R5 Controls) | `PASS` | `oracle_audited=True`, AST findings=`0`, hygiene findings=`0`, required R5 controls=`16` |

## 2. Explicit Constructive Obstructions Verified (`Law 5`)

- **V1 (Finite-Gain Droop & Hunting):** Every finite proportional gain leaves strict positive droop `e_ss = 1/(1+K) > 0`; crossing `K_crit = 10` (`a1*a2 = a0*a3 = 66`) flips damping into exponential hunting (`min_supercrit_blowup_k_ge_12 = 95.939777x`), and zero damping (`a1 = 0`) destabilizes all `K > 0` (`min Re(eig) = 0.5`).
- **V2 (Inline-4 `k=2`, Non-Mirror Moments, Inline-6 `k=3`):** Flat-plane Inline-4 retains `100%` (`1.0`) of secondary `k=2` force until cancelled by a counter-rotating `2x` Lanchester pair (`4e-15`); breaking mirror symmetry in a cyclic 6-phase schedule destroys rocking-moment cancellation (`norm = 1.1547005384`); mirror Inline-6 retains `100%` (`1.0`) of tertiary `k=3` resonance (exact twin of Tourbillon `k = mN` resonance).
- **V3 (Cauchy-Schwarz Skew, Betz Choking & Physical Domain):** Skewing `80%` of a width-`B` update onto `1` coordinate strictly raises both exact-Q quadratic energy and empirical softmax KL for every `B >= 2`; over-extracting at `a = 2/3` chokes power to `8/27` (`50%` of Betz peak); and unphysical `a = 2` violates the ceiling (`C_p(2) = 8/1 > 16/27`), proving `(4 - 3a) >= 0` is strictly necessary.
- **V4 (Desynchronized Frame Leakage & Regenerative Loss):** Shuffling Park frame phase restores `0.536869539234` cross-axis leakage vs `0.0` synchronized; every strictly dissipative forward/reverse efficiency pair satisfies `eta1 * eta2 < min(eta1, eta2) < 1`.
- **V5 & V6 (Cavitation Clipping, Permutation Null & Capsizing):** Unshrouded outlier streams cavitate (`mean_sigma_raw = 0.2787539004 < 1.0`), and a matched-norm permutation/sign-flip null gives exact `0%` lift (`1.0x`) while Hadamard-64 lifts margin by `29.2493x` strictly above `sigma_c = 1.0`; top-heavy `GM = -2 < 0` capsizes (`57.8000675506x`) vs ballasted `GM = +2 > 0` (`1.0x`).

## 3. Scope & Non-Bridging Disclosure (`Law 4` / `Law 5`)

- Strict **`NO_FORCED_BRIDGE`** to `Track S102` (biological connectome / spike kinetics) despite Turn-0 lexical overlap on `damping`.
- Pure-`Init` Lean `4.36.0` certifies exact integer/rational algebraic and order theorems; continuous ODE RK4 trajectories and floating-point softmax KL are numerical CPU benchmarks explicitly separated from kernel proofs.
