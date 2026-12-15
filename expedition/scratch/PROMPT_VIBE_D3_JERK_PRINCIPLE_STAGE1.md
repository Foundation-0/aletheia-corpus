Build a clean, self-contained, 100% deterministic exact-Z/Q mathematical verification and audit suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/d3_jerk_principle/` investigating the **Third-Difference ($\Delta^3$) Jerk Principle** (spectral Nyquist selectivity, anisotropic-valley optimizer damping with matched $\Delta^1/\Delta^2$ controls, discrete minimum-jerk $\Delta^6 x = 0$ variational optimality, and residual-depth curvature vs ping-pong separation).

### Strict Requirements
1. First, inspect if `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/aletheia_d3_principle/` exists on disk and note briefly in the JSON audit summary what files exist (do NOT blindly copy unverified claims; verify EVERY single number independently from scratch!).
2. Pure Python stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`). ZERO third-party imports, ZERO floating-point arithmetic anywhere, ZERO bare `assert`s (use explicit `check(cond, label)` counting `total` and `failures` so `-I -B`, `-I -O -B`, and `-I -B -W error` execute identically!).
3. Write deterministic `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/d3_jerk_principle/D3_JERK_PRINCIPLE_CERT.json` (sorted keys, exact rational strings/integers, zero timestamps).
4. ZERO AI/vendor/CLI mentions, ZERO internal tracking IDs (`Rank *`, `EXP-*`, `SOP-*`, `LPI-*`, `HWI-*`, `Track S*`), ZERO `/home/<user>` paths inside generated code or JSON!

### Verify All 4 Pillars with Exact Zero-Shared-Code Cross-Checks

#### Pillar 1 — Exact Algebraic Annihilation Kernel & Nyquist Spectral Selectivity of $\Delta^k$ (`k = 1, 2, 3`)
- Define backward differences on discrete sequences `x`:
  - `D1(x)[t] = x[t] - x[t-1]`
  - `D2(x)[t] = x[t] - 2*x[t-1] + x[t-2]`
  - `D3(x)[t] = x[t] - 3*x[t-1] + 3*x[t-2] - x[t-3]`
- Verify exact polynomial annihilation across arbitrary rational polynomials `P(t) = c0 + c1*t + c2*t^2 + c3*t^3`:
  - `D1(1) = 0`, `D1(t) = 1 != 0`;
  - `D2(c0 + c1*t) = 0`, `D2(t^2) = 2 != 0`;
  - `D3(c0 + c1*t + c2*t^2) = 0` IDENTICALLY (zero distortion of constant-acceleration / quadratic curvature!), while `D3(t^3) = 6 != 0` (exact cubic inflection / jerk detector!).
- Verify exact squared frequency-response transfer function `|H_k(w)|^2 = (2 - 2*cos(w))^k` over exact rationals `c = cos(w) in {-1, -1/2, 0, 1/2, 3/4, 7/8, 15/16, 1}` AND directly by applying `D1, D2, D3` to exact real-valued discrete modes `x_t = T_t(c)` (Chebyshev recurrence `T_0=1, T_1=c, T_{t+1}=2c*T_t - T_{t-1}`, pure `Fraction`!):
  - At Nyquist (`c = -1`, alternating `(-1)^t`): `|D1|^2 = 4`, `|D2|^2 = 16`, `|D3|^2 = 64`!
  - At low frequency (`c = 15/16`): `|D1|^2 = 1/8`, `|D2|^2 = 1/64`, `|D3|^2 = 1/512` -> Nyquist-to-low-frequency selectivity ratio jumps `32x -> 1024x -> 32768x`!

#### Pillar 2 — Exact Discrete Minimum-Jerk Variational Optimality (`D^6 x = 0` Quintic vs `D^2`, `D^4`) & Curvature-Preserving Denoising
- Solve the exact rational linear system minimizing `J_k(x) = sum_t (D^k x[t])^2` for `k = 1, 2, 3` over a finite grid `t = 0..T` (`T = 10`) with fixed boundary conditions (`x_0, x_1, x_2` and `x_{T-2}, x_{T-1}, x_T` matching prescribed position, velocity, and acceleration!).
- Verify via exact `Fraction` Gaussian elimination:
  1. For `k = 3`, the unique exact minimizer satisfies the exact discrete 6th-order Euler-Lagrange equation `D^6 x = 0` at every interior node (zero residual!), is an exact degree-5 polynomial (discrete quintic S-curve!), and strictly beats both `k=1` and `k=2` solutions in `J_3` energy (verify Pythagorean excess `J_3(x* + h) = J_3(x*) + J_3(h) > J_3(x*)` for any non-zero boundary-preserving perturbation `h`!).
  2. **Residual-Depth Curvature vs Odd-Even Layer Ping-Pong Denoising**: On exact test trajectories `y[t] = (a*t^2 + b*t + c) + A*(-1)^t` (pure quadratic layer curvature + alternating odd-even Nyquist ping-pong), solve the exact penalized proximal smoother `min_x ||x - y||_2^2 + lam * ||D^k x||_2^2` for `k = 1, 2, 3` at matched Nyquist attenuation (`lam_k` scaled so all three attenuate `(-1)^t` by the EXACT same factor, e.g., `lam_1 * 4 = lam_2 * 16 = lam_3 * 64`!).
  - Compute exact rational **quadratic-curvature distortion error** `||x_hat - y_clean||_2^2` for `k = 1, 2, 3`: prove that **`k = 3` achieves ZERO distortion on the quadratic curvature component** (distorts ONLY the Nyquist component as desired!), whereas **`k = 1` and `k = 2` BOTH incur large non-zero curvature bias** at the exact same Nyquist suppression!

#### Pillar 3 — Exact Anisotropic-Valley Optimizer Stability & Matched `D1 / D2 / D3` Control Benchmark (Honest Law-4 Regime Boundaries!)
- Consider the exact rational 2D ill-conditioned quadratic bowl `f(u, v) = (1/2) * (u^2 + kappa * v^2)` (`kappa = 25` and `kappa = 100`) and 1D scalar modes `lambda in {1, kappa}` under discrete gradient descent / heavy-ball momentum augmented with exact `D^k` damping (`k = 1, 2, 3`):
  `x_{t+1} = x_t - eta * lambda * x_t + beta * (x_t - x_{t-1}) - gamma_k * D^k(x)[t]`
  (Note: `D^1` is standard velocity friction, `D^2` is acceleration damping, `D^3` is jerk damping!).
- Compute the exact **Jury / Schur-Cohn stability certificate** (pure exact `Fraction`!) for the characteristic polynomial of each recurrence (`degree 2` for `D^1`, `degree 2` for `D^2`, `degree 3` for `D^3` — check exact Jury conditions `P(1)>0, (-1)^d P(-1)>0, |a_0| < a_d`, and for degree 3: `a_3^2 - a_0^2 > |a_3 a_1 - a_0 a_2|`!) to map the EXACT stability region!
- Run exact `Fraction` multi-step trajectories (`T = 40` steps) comparing matched `D^1`, `D^2`, and `D^3` damping on:
  1. Steep oscillating mode (`lambda = kappa`, edge of Nyquist instability `eta * kappa` near `2`),
  2. Flat slow mode (`lambda = 1`, where velocity friction `D^1` slows down progress),
  3. **HONEST STABILITY BOUNDARY CHECK**: also find and record an explicit rational `gamma_3` value that VIOLATES the degree-3 Jury stability condition and diverges (confirming that jerk damping has a finite stability window and is NOT unconditionally stable!).
  - Report honestly whether `D^3` achieves a strictly larger stable step size `eta_max` or better flat-mode retention at matched steep-mode Nyquist damping than `D^1`/`D^2`, OR where `D^2`/`D^1` wins! Zero cherry-picking!

#### Pillar 4 — Negative Controls & Tamper Rejection
- Verify explicit negative controls:
  1. Unstable `gamma_3` outside Jury boundary produces growing norm (`|x_T| > |x_0|`) AND Jury test returns `stable=False`,
  2. Cubic polynomial `t^3` is NOT annihilated by `D^3` (`D^3(t^3) = 6 != 0`),
  3. Non-optimal perturbation `h != 0` strictly increases `J_3` energy above `x*`.

### Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/d3_jerk_principle/verify_d3_jerk_principle.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/d3_jerk_principle/D3_JERK_PRINCIPLE_CERT.json`
3. Run 3x parity check: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — confirm `failures=0` and bit-identical SHA-256 of `D3_JERK_PRINCIPLE_CERT.json` across all 3 runs!
4. Write a concise receipt (`<=22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/d3_jerk_principle_receipt.txt` with `CHECKS_3X`, `CERT_SHA256`, `NYQUIST_SELECTIVITY_D1_D2_D3`, `PROXIMAL_CURVATURE_BIAS_D1_D2_D3`, `OPTIMIZER_HONEST_VERDICT`, `JURY_STABILITY_BOUNDARY`, and `DISK_AUDIT_NOTE`.
