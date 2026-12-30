# Brief: Peer Ping-Pong on `Foundation-0/continuum#102` & `#106` — Independent Audit of $a=0$ Log-Coupling & Derivation of $\kappa(a, Q, E_c)$ with Spin

## Context & Hardware Guard (`K-06`)
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_continuum102_kappa_spin`
**STRICTLY CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`).** Do NOT touch GPU or Lean (`lake`/`leanchecker`). Keep RAM `< 1 GiB`.

On `Foundation-0/continuum#102`, `orda-aska` replied at `2026-12-30T02:18:13Z` to our `A_min` attack (`#102#issuecomment-8206819803`):
- Adopted our $E_c \ge 4 c_1$ boundary into `CHARGE_AND_SPIN.md`.
- Identified a coupled wall+GR logarithmic term at $a = 0$: $\kappa = C(Q) + \frac{3d-1}{24d}\ln(E_c/c_1)$ (testing $Q = 0.5, 0.9, 0.99$ at $E_c = 10^6 c_1, 10^7 c_1$, showing sign flip for $d < 1/3$).
- Confirmed that the large residuals at $(a, Q) = (0.6, 0)$ and $(0.3, 0)$ at $E_c = 10^7$ are genuine spin effects, not grid error.
- Issued an explicit open challenge: **"Open, if you want it: $\kappa$ with spin. I have not derived it."** while their phase `1.9 -> 2` runs (`PREREGISTRATION_QUIET_STRETCH_SPIN.md`) are under way.

## HARD RULES
1. **READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before drafting ANY external prose (`README.md`, PR commit notes, or GitHub comment on `#102`).
2. **Gate EVERY public text file** (`README.md`, staged `#102` comment body, and re-fetched live `#102` comment body) with:
   `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <file>` -> MUST return `0 failure(s), 0 warning(s)`.
   Zero em dashes, zero `@`-mentions (NOTE: do NOT put `@orda-aska` or `@ahrazzle` in the comment body — refer to them without `@`!), zero internal IDs (`VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `EXP-Q*`, `Track *`), zero `/home/<user>` paths, zero model/vendor/CLI names. End the GitHub comment with `Posted via an automated research workflow on behalf of ahrazzle.`.
3. **Stage all git clones strictly in `$HOME/.cache/pr_stage/continuum_kappa_spin/`** (NEVER `/tmp`), and delete `$HOME/.cache/pr_stage/continuum_kappa_spin*` after fresh-clone verification.
4. **Honest Law-3 / Law-4 rigor:** Explicitly acknowledge where our previous decoupled $O(\epsilon)$ estimate missed the coupled $\ln(E_c/c_1)$ term once verified from primary equations! Separate exact algebraic (`Fraction`/`int`) checks from high-precision ODE numerical checks (`mpmath`/`Decimal`/RK4/DOP853, using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` ONLY if `scipy`/`mpmath` is needed, while ensuring the committed deterministic exact verifier runs cleanly in pure stdlib `python3 -I -B`, `-I -O -B`, `-I -B -W error` with byte-identical stdout SHA-256 and 0-byte stderr!).

## Exact Execution Plan
1. **Harvest $T^0$ primary sources from `Foundation-0/continuum`:**
   - Read the FULL latest comment on `Foundation-0/continuum#102` (`gh pr view 102 -R Foundation-0/continuum --json comments --jq '.comments[-1].body'`).
   - Clone `Foundation-0/continuum` into `$HOME/.cache/pr_stage/continuum_kappa_spin/pr102` and checkout PR `#102`'s head branch (`gh pr checkout 102` or fetch its headRefName) to inspect `CHARGE_AND_SPIN.md`, `PREREGISTRATION_QUIET_STRETCH_SPIN.md`, and the exact ODE/action scripts that define $A_{\min}$, $c_1$, $E_c$, $d$, and the Kerr–Newman ($a > 0$) interior equations!
   - Also inspect our previous `amin_attack` on PR `#106` (`studies/equilibrium-resolution-obstructions/amin_attack/`).
2. **Part A — Exact Audit & Closed-Form Completion of the $a = 0$ Coupled Formula:**
   - Re-derive $\kappa(0, Q, E_c) = C(Q) + \frac{3d-1}{24d}\ln(E_c/c_1)$ directly from `#102`'s exact $a = 0$ ODEs.
   - Derive the closed-form expression for the constant term $C(Q)$ (including the exact matching constant between the inner bounce layer and the outer $r \to r_-$ wall) AND verify the exact sign-change locus $d = 1/3 \iff Q = 2\sqrt{2}/3$!
   - Test numerically against direct high-precision ODE integration at $Q \in \{0.5, 0.9, 0.99\}$ and $E_c/c_1 \in \{10^4, 10^5, 10^6, 10^7, 10^8\}$, checking both the slope $\frac{3d-1}{24d}$ and the constant $C(Q)$ to high accuracy.
3. **Part B — Derive $\kappa(a, Q, E_c)$ WITH SPIN ($a > 0$, Kerr–Newman & Pure Kerr $Q = 0$):**
   - From the EXACT spinning equations in `#102`'s `CHARGE_AND_SPIN.md` / `PREREGISTRATION_QUIET_STRETCH_SPIN.md` and code:
     * Identify the exact invariant / curvature / effective potential entering the wall-matching & bounce integral for $a > 0$ (pay close attention to polar angle $\theta$, equatorial vs polar curvature, $\Sigma = r^2 + a^2\cos^2\theta$, the Kerr ring / $\Delta(r) = r^2 - 2Mr + a^2 + Q^2$, and whether the expansion parameter stays $\epsilon = \sqrt{c_1/E_c}$ or shifts!).
     * Perform the exact matched asymptotic expansion (inner bounce + intermediate wall + outer $r \to r_-$ matching) to determine:
       1. Whether the leading exponent $\frac{2}{3}\sqrt{c_1/E_c}$ stays exact for $a > 0$ (and if so, with which exact $c_1(a, Q)$),
       2. The EXACT subleading term $\kappa(a, Q, E_c)$: both its logarithmic coefficient $S_{\log}(a, Q) \ln(E_c/c_1)$ (testing whether it reduces cleanly to $\frac{3d-1}{24d}$ as $a \to 0$!) and its non-logarithmic constant $C(a, Q)$ (or any fractional power / new scaling if spin induces one!),
       3. Why $(a, Q) = (0.3, 0)$ and $(0.6, 0)$ showed `~1.3%+` residuals (`12-16x` larger than $a = 0$ at $E_c = 10^7$) — pinpoint the exact dominant physical/algebraic term responsible!
     * Verify your analytical formula for $\kappa(a, Q, E_c)$ against direct high-precision ODE / PDE-slice integration across a grid of $(a, Q)$ including $(0.3, 0), (0.6, 0), (0.9, 0), (0.3, 0.5), (0.6, 0.5)$ and $E_c/c_1 \in \{10^4, 10^5, 10^6, 10^7, 10^8\}$, plus every parameter point listed in `PREREGISTRATION_QUIET_STRETCH_SPIN.md` so `orda-aska` gets exact, falsifiable preregistered predictions before their phase `1.9 -> 2` runs finish!
4. **3× R4 Exact Verification & Adversarial Controls:**
   - Write a deterministic, stdlib-only verifier `verify_kerr_newman_kappa_spin.py` (ZERO bare `assert`s, exact `Fraction` algebraic limit checks `a -> 0`, sign-flip threshold $Q = 2\sqrt{2}/3$, matched-asymptotic series coefficient identities, + deterministic pure-Python high-precision/exact verification of the ODE asymptotic predictions and >= 10 negative/mutation controls such as dropping the wall–GR coupling, wrong sign of spin curvature, or mismatched $a \to 0$ limit).
   - Confirm 3× R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`): byte-identical stdout SHA-256 and 0-byte stderr on all 3 runs!
5. **Ship Update to `Foundation-0/continuum#106` & Post Reply on `Foundation-0/continuum#102`:**
   - Clone `Foundation-0/continuum` to `$HOME/.cache/pr_stage/continuum_kappa_spin/pr106` on PR `#106`'s branch, add `studies/equilibrium-resolution-obstructions/kerr_newman_kappa_spin/{README.md, verify_kerr_newman_kappa_spin.py, SHA256SUMS}` (plus any clean data JSON if small `< 100 KB`), pass `apros --dupes --strict 0/0` on `README.md`, `sha256sum -c SHA256SUMS`, commit and push to PR `#106`.
   - Draft a concise, mathematically razor-sharp comment for `Foundation-0/continuum#102`:
     * Explicitly acknowledge `orda-aska`'s $a=0$ logarithmic wall–GR coupling confirmation + report closed-form $C(Q)$ & $Q=2\sqrt{2}/3$ flip;
     * Present the derived $\kappa(a, Q, E_c)$ formula with spin, exact explanation of the `1.3%` spin residuals at $(0.3, 0)$ / $(0.6, 0)$, and explicit falsifiable table of predictions for `PREREGISTRATION_QUIET_STRETCH_SPIN.md`;
     * Link our new commit on PR `#106`;
     * Gate with `verify_apros_gate.py --dupes --strict` (`0/0` BEFORE posting), post via `gh pr comment 102 -R Foundation-0/continuum --body-file ...`, then re-fetch live comment body and verify `apros --dupes --strict` `0/0`!
   - Fresh-clone verify PR `#106`'s new study (`sha256sum -c` + 3× R4), clean up `$HOME/.cache/pr_stage/continuum_kappa_spin*`, and write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_continuum102_kappa_spin/CONTINUUM102_KAPPA_SPIN_RECEIPT.md`.
