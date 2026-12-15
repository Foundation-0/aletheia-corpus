Build a clean, self-contained, 100% deterministic exact-Z/Q mathematical verification and audit suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/causal_endocrine_gating/` investigating **Dual-Timescale Causal Endocrine Gating** (fast reflex state coupled to a verified slow broadcast state `g_t` with exact convex box trapping, Schur-Cohn stability, matched single-timescale ablations under regime shifts + transient glitches, and prefix-causality / hysteresis guarantees).

### Strict Requirements
1. First, inspect if `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/causal_endocrine_fv/` exists on disk and note briefly in the JSON audit summary what files exist (do NOT blindly copy unverified claims; verify EVERY single number independently from scratch!).
2. Pure Python stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`). ZERO third-party imports, ZERO floating-point arithmetic anywhere, ZERO bare `assert`s (use explicit `check(cond, label)` counting `total` and `failures` so `-I -B`, `-I -O -B`, and `-I -B -W error` execute identically!).
3. Write deterministic `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/causal_endocrine_gating/CAUSAL_ENDOCRINE_GATING_CERT.json` (sorted keys, exact rational strings/integers, zero timestamps).
4. ZERO AI/vendor/CLI mentions, ZERO internal tracking IDs (`Rank *`, `EXP-*`, `SOP-*`, `LPI-*`, `HWI-*`, `Track S*`), ZERO `/home/<user>` paths inside generated code or JSON!

### Verify All 4 Pillars with Exact Zero-Shared-Code Cross-Checks

#### Pillar 1 — Exact Convex Trapping Box & Linearized Coupled 2x2 Schur-Cohn Stability
- Consider the exact rational discrete dual-timescale coupled controller:
  - Slow broadcast state ("endocrine" envelope): `g_{t+1} = (1 - eps) * g_t + eps * phi(s_t)` where `eps in (0, 1]` (e.g. `eps = 1/8, 1/16`) and sensor signal `phi(s_t) in [0, 1]`.
  - Fast reflex state ("cortical" response): `x_{t+1} = (1 - alpha) * x_t + alpha * u_t(s_t, g_t)` where `alpha in (0, 1]` is fast (e.g. `alpha = 3/4`).
- Verify exact **convex box invariance**: whenever `0 < eps <= 1`, `g_0 in [0, 1]`, and `phi(s_t) in [0, 1]` for all `t`, prove and verify `g_t in [0, 1]` for EVERY step AND exact contraction bound `|g_{t+1} - g'_{t+1}| <= (1 - eps) * |g_t - g'_t|` for identical inputs!
- For coupled linear feedback `x_{t+1} = (1 - alpha) x_t - k_g g_t`, `g_{t+1} = eps * k_x x_t + (1 - eps) g_t`, verify exact `2x2` **Jury / Schur-Cohn stability inequalities** (`1 - tr + det > 0`, `1 + tr + det > 0`, `|det| < 1`) over `Fraction` across a grid of `(eps, alpha, k_g * k_x)` and identify the exact rational critical feedback product `K_crit = (k_g * k_x)_crit` separating contracting trajectories from unstable oscillations!

#### Pillar 2 — Matched Single-Timescale vs Dual-Timescale Ablations Under Regime Shifts + Impulse Glitches (Honest Law-4 Comparison!)
- Design exact rational deterministic discrete workloads (`T = 60` steps, ZERO floats/RNGs) simulating compute-tier / precision-gating load `s_t in [0, 1]`:
  - **Workload A (Mixed Regime Shift + Transient Glitches — realistic load):** low regime (`s=1/8`) with isolated 1-step transient spikes (`s=1`), followed by sustained high regime (`s=7/8`) with isolated 1-step dips (`s=0`), then return to low regime.
  - **Workload B (Pure Boundary Chatter):** load alternating around threshold `1/2 +/- 1/16` (`9/16, 7/16, 9/16, 7/16, ...`).
  - **Workload C (Clean Glitch-Free Step, Zero Switch Cost — honest null where fast single-timescale wins!):** clean step `1/8 -> 7/8` with zero noise and `switch_penalty = 0`.
- Compare 3 matched controllers in exact `Fraction` arithmetic:
  1. **Fast Single-Timescale (`FAST_ONLY`, `eps = 1`):** switches discrete mode/tier directly from raw `s_t` (instant reaction, vulnerable to glitches & chatter).
  2. **Slow Single-Timescale (`SLOW_ONLY`, `eps = 1/8`, no fast reflex):** drives output solely from slow `g_t` (glitch-immune, lags on sustained shifts).
  3. **Dual-Timescale Causal Endocrine + Fast Reflex (`DUAL_ENDOCRINE`):** slow `g_t` (`eps = 1/8`) gates coarse precision/mode tier with exact rational Schmitt-trigger hysteresis deadband `[theta_low, theta_high]` (e.g. `[3/8, 5/8]`), while fast reflex `x_t` (`alpha = 3/4`) tracks continuous residual load within the active tier!
- Compute exact rational `tracking_mse`, `tier_switch_count`, `glitch_false_triggers`, and `total_cost = tracking_mse + c_sw * tier_switch_count` (`c_sw = 1/4` and `c_sw = 0`).
- Report HONESTLY both:
  - Where `DUAL_ENDOCRINE` strictly beats BOTH `FAST_ONLY` and `SLOW_ONLY` (Workload A with switch cost & Workload B eliminating `100%` of boundary chatter!), AND
  - Where `FAST_ONLY` beats `DUAL_ENDOCRINE` (Workload C with zero noise and zero switch cost!).

#### Pillar 3 — Exact Prefix Causality (Non-Anticipation) & Monotone Tier Hysteresis Certification
- Verify exact **Prefix Causality (`CausalEndocrineGate`)**: for multiple cutoff times `T_0 in {10, 25, 40}`, mutate future inputs `s_t` arbitrarily for all `t >= T_0` and verify `(x_t, g_t, tier_t)` are **100% bit-identical** for EVERY `0 <= t < T_0`!
- Verify exact **Hysteresis Stability**: on Workload B (`9/16, 7/16` oscillation inside deadband `[3/8, 5/8]`), prove `tier_switch_count == 0` for `DUAL_ENDOCRINE` vs `tier_switch_count == T - 1` (`100%` chatter!) for un-hysteretic `FAST_ONLY`!

#### Pillar 4 — Adversarial Negative Controls (100% Rejection!)
1. **Feedback-gain instability control:** Choose `k_g * k_x > K_crit` violating Schur-Cohn (`det >= 1` or `1 + tr + det <= 0`) and confirm Jury returns `stable=False` AND simulated trajectory diverges (`|x_T| > |x_0|`).
2. **Non-causal lookahead mutant:** Controller peeking at `s_{t+1}` fails prefix-causality test (`first_diff_t == T_0 - 1 < T_0`).
3. **Out-of-range step-size mutant (`eps = 5/4 > 1`):** Breaks convex box invariance (`g_t` exits `[0, 1]`).

### Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/causal_endocrine_gating/verify_causal_endocrine_gating.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/causal_endocrine_gating/CAUSAL_ENDOCRINE_GATING_CERT.json`
3. Run 3x parity check: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — confirm `failures=0` and bit-identical SHA-256 of the JSON across all 3 runs!
4. Write a concise receipt (`<=22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/causal_endocrine_gating_receipt.txt` with `CHECKS_3X`, `CERT_SHA256`, `WORKLOAD_A_VERDICT`, `WORKLOAD_B_CHATTER_CUT`, `WORKLOAD_C_HONEST_NULL`, `PREFIX_CAUSALITY`, `NEG_CONTROLS`, and `DISK_AUDIT_NOTE`.
