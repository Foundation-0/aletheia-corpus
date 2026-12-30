ALETHEIA-SCOPE: pure-lean

# Pure General Relativity Asymptotic Analysis: Exact Spin-Coupled $\kappa(a, Q, E_c)$ for `Foundation-0/continuum#102` & `#106`

## Scope & Hardware Guard
- Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus12_continuum102_kappa_spin`
- Prior draft workspace (inspect existing scripts first so nothing is wasted): `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_continuum102_kappa_spin/work`
- Strictly pure general relativity / applied mathematics / exact rational & ODE asymptotics on CPU only. Do NOT touch Lean (`lake`/`leanchecker`). Keep RAM `< 2 GiB`. Use system `python3 -I -B` (standard library `fractions`, `decimal`, `math`, `json`, `hashlib`, plus `sympy`/`mpmath`/`scipy` only if already available in system Python; the final committed verifier MUST be 100% Python stdlib with zero bare `assert`s).

## Physics Context (`Foundation-0/continuum#102`)
On `Foundation-0/continuum#102`, `orda-aska` replied at `2026-12-30T02:18:13Z`:
- Adopted our $E_c \ge 4 c_1$ boundary into `CHARGE_AND_SPIN.md`.
- Identified a coupled wall+GR logarithmic term at zero spin ($a = 0$):
  $$\kappa(0, Q, E_c) = C(Q) + \frac{3d - 1}{24d} \ln(E_c / c_1)$$
  (tested at $Q = 0.5, 0.9, 0.99$ and $E_c / c_1 = 10^6, 10^7$, confirming sign flip for $d < 1/3 \iff Q > 2\sqrt{2}/3$).
- Confirmed that the `~1.3%+` residuals at $(a, Q) = (0.6, 0)$ and $(0.3, 0)$ at $E_c = 10^7$ are genuine spin effects (`12-16x` larger than $a = 0$), not grid discretization error.
- Issued an explicit open challenge: **"Open, if you want it: $\kappa$ with spin. I have not derived it."** while their phase `1.9 -> 2` numerical runs (`PREREGISTRATION_QUIET_STRETCH_SPIN.md`) are under way.

## Exact Objectives
1. **Harvest Primary Sources:**
   - Fetch the latest comment on `Foundation-0/continuum#102` (`gh pr view 102 -R Foundation-0/continuum --json comments --jq '.comments[-1].body'`).
   - Clone `Foundation-0/continuum` into `$HOME/.cache/pr_stage/continuum_opus12/pr102` (clean up any leftover `$HOME/.cache/pr_stage/continuum_kappa_spin` if present!), checkout PR `#102`'s branch, and inspect `CHARGE_AND_SPIN.md`, `PREREGISTRATION_QUIET_STRETCH_SPIN.md`, and the exact ODE / action code defining $A_{\min}$, $c_1$, $E_c$, $d$, and the Kerr–Newman ($a > 0$) interior equations.
   - Inspect our previous `studies/equilibrium-resolution-obstructions/amin_attack/` on PR `#106` and any scripts in `vibe_continuum102_kappa_spin/work/` (such as `repro_spinless.py`, `derive_log3.py`, `compare_systems.py`).
2. **Part A — Exact Audit & Closed-Form $C(Q)$ at $a = 0$:**
   - Re-derive $\kappa(0, Q, E_c) = C(Q) + \frac{3d-1}{24d}\ln(E_c/c_1)$ rigorously by matched asymptotic expansion from `#102`'s exact $a = 0$ system.
   - Derive the exact closed-form expression for the non-logarithmic constant $C(Q)$ (inner bounce + intermediate wall + outer $r \to r_-$ matching) and confirm the exact sign-change locus $d = 1/3 \iff Q = 2\sqrt{2}/3$.
   - Independently integrate the exact $a = 0$ ODE to high precision across $Q \in \{0.5, 0.9, 0.99\}$ and $E_c / c_1 \in \{10^4, 10^5, 10^6, 10^7, 10^8\}$, verifying both the logarithmic slope and the constant $C(Q)$ to high accuracy.
3. **Part B — Complete Matched Asymptotic Derivation of $\kappa(a, Q, E_c)$ WITH SPIN ($a > 0$, Kerr & Kerr–Newman):**
   - From `#102`'s exact spinning equations (`CHARGE_AND_SPIN.md`, `PREREGISTRATION_QUIET_STRETCH_SPIN.md`, and source code):
     * Identify every geometric invariant, polar-angle dependence ($\theta$, $\Sigma = r^2 + a^2\cos^2\theta$, $\Delta(r) = r^2 - 2Mr + a^2 + Q^2$, Kretschmann / Weyl scalars, effective potential / frame-dragging / sign-changing invariants) entering the bounce and wall matching for $a > 0$.
     * Perform the rigorous matched asymptotic expansion (inner bounce layer + intermediate wall layer + outer $r \to r_-$ Cauchy horizon layer) to determine:
       1. Whether the leading exponent $\frac{2}{3}\sqrt{c_1 / E_c}$ holds with spin (and exact $c_1(a, Q)$),
       2. The exact subleading $\kappa(a, Q, E_c)$: both the exact logarithmic coefficient $S_{\log}(a, Q)$ (verifying exact reduction to $\frac{3d-1}{24d}$ as $a \to 0$!) AND the exact constant / any fractional-power or angular correction term $C(a, Q)$ (or prove cleanly if a new leading-order scaling appears!),
       3. The exact physical & algebraic origin of the `~1.3%+` spin residuals observed at $(a, Q) = (0.3, 0)$ and $(0.6, 0)$ at $E_c = 10^7$.
     * Validate numerically against direct high-precision ODE integration across $(a, Q) \in \{(0.3, 0), (0.6, 0), (0.9, 0), (0.3, 0.5), (0.6, 0.5)\}$ and $E_c / c_1 \in \{10^4, 10^5, 10^6, 10^7, 10^8\}$, PLUS produce a complete table of falsifiable numerical predictions for EVERY parameter point listed in `PREREGISTRATION_QUIET_STRETCH_SPIN.md`!
4. **3× R4 Pure-Stdlib Verifier & Adversarial Controls:**
   - Write a deterministic, zero-bare-`assert`, stdlib-only verifier `verify_kerr_newman_kappa_spin.py` verifying:
     * Exact rational (`Fraction`) identities: $a \to 0$ limit recovery, sign-flip locus $Q^2 = 8/9$, asymptotic matching series identities, exact pole/coefficient structure;
     * Independent high-precision deterministic ODE residual convergence check across the $(a, Q, E_c)$ grid;
     * At least 12 adversarial negative controls (e.g., dropping wall–GR coupling, wrong sign of spin term, wrong $a \to 0$ limit, mis-scaled $E_c$, shifted sign-flip threshold) — all rejected with exit code 1.
   - Verify 3× R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`): RC=0, 0-byte stderr, byte-identical stdout SHA-256!
5. **Mandatory `apros` Writing Gate, PR `#106` Push & PR `#102` Peer Comment:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!
   - Zero internal run tags (`SOP-*`, `LPI-*`, `CS-*`, `EXP-Q*`, `Track *`), zero `/home/<user>` paths, zero em dashes (`—`), zero `@`-mentions (refer to `orda-aska` and `ahrazzle` without `@`!), zero tool/vendor/system names.
   - End the GitHub comment on `#102` with: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Gate `README.md`, the staged `#102` comment body, and the re-fetched LIVE `#102` comment body with:
     `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <file>` -> `0 failure(s), 0 warning(s)`.
   - Push `studies/equilibrium-resolution-obstructions/kerr_newman_kappa_spin/{README.md, verify_kerr_newman_kappa_spin.py, predictions.json, R4.txt, SHA256SUMS}` to PR `#106`'s branch on `Foundation-0/continuum`.
   - Post the verified reply comment on `Foundation-0/continuum#102` acknowledging their $a=0$ coupled-log confirmation, giving closed-form $C(Q)$, presenting the exact spinning $\kappa(a, Q, E_c)$ derivation, explaining the `1.3%+` spin residuals, giving the preregistered predictions table for `PREREGISTRATION_QUIET_STRETCH_SPIN.md`, and linking our new PR `#106` commit.
   - Fresh-clone verify PR `#106`'s new study (`sha256sum -c SHA256SUMS` + 3× R4), delete `$HOME/.cache/pr_stage/continuum_opus12*`, and write full receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus12_continuum102_kappa_spin/OPUS12_CONTINUUM102_KAPPA_SPIN_RECEIPT.md`.
