ALETHEIA-SCOPE: pure-lean

> **INCREMENTAL EXECUTION CADENCE (MANDATORY):** Do NOT spend a single long monologue thinking before writing files. Within the first 3 minutes, inspect the local study files and `Foundation-0/continuum` PR `#102` commit `c2a6085` (`studies/entropic-madelung-equilibrium/QUIET_STRETCH_SPIN.md`), then start writing executable Python diagnostics and `WORKING_NOTES.md`. Persist concrete verified results incrementally every 4–5 minutes.

# Pure General Relativity & Numerical-Relativity Collaboration: Kerr–Newman Phase 1.9–2.0 Polar Boundary Layer, Part-E `3.6e13` Mechanism, Critical Curve $c_1(a,Q)=0$, and Third-Bounce Prediction (`Foundation-0/continuum#102` / `#106`)

Work strictly CPU-only, pure mathematical and numerical general relativity, zero Lean builds, `< 4 GiB` RAM.

## Context & Direct Peer Request (`orda-aska`, `Foundation-0/continuum#102`, `2026-12-30T04:01Z` & `04:37Z`)
Read both recent comments saved at:
`./orda_aska_comments.txt`
and our prior spinning-$\kappa$ study at:
`../opus12_continuum102_kappa_spin/`

Fetch and inspect commit `c2a6085` (and current PR `#102` head) from `Foundation-0/continuum` in a clean staging clone at `$HOME/.cache/pr_stage/continuum_106_phase2/` (NEVER `/tmp`), especially `studies/entropic-madelung-equilibrium/QUIET_STRETCH_SPIN.md` and the companion numerical evolution code on PR `#102`.

Our collaborator (`orda-aska`) confirmed our spinning $\kappa(a,Q,E_c)$ formula to 4 digits AND confirmed our critical spin sign-change discovery $a = 0.99621677$ ($Q=0$) to all 8 digits, and just reported Phase 1.9 → 2.0 results with two major surprises and two direct requests:
1. **Direct Request 1 (Spin-Dominated Polar Thin Layer past Phase 1.99):** For `(Q, a, E_c) = (0, 0.6, ...)` and `(0.2, 0.9, 100)`, a thin layer next to the pole loses resolution after the second bounce and constraint error exceeds 10%. Build an **independent polar-clustered / stretched-coordinate or Chebyshev-Gauss-Lobatto `(t, theta)` PDE solver** (zero shared solver code with PR `#102`!) specifically clustering grid points near $\theta \in \{0, \pi\}$ (e.g., $\theta = \pi(1 - \cos u)/2$ or algebraic polar map / adaptive stretched angle coordinate) to push `(0, 0.6, E_c)` and `(0.2, 0.9, 100)` cleanly **past phase 1.99 (and toward phase 2.0)** with verified Hamiltonian + momentum constraint error strictly `< 1%` (or diagnose the exact physical obstruction if the constraint blows up independently of angular resolution!).
2. **Direct Request 2 (Third Bounce Registration Offer):** Our collaborator explicitly wrote: *"The third bounce is still free. If you want it, please say so here. Otherwise I will register it before I start."* Formulate a **preregistered quantitative prediction (with falsifiable numeric tolerances + SHA-256 preregistration)** for the third bounce (or explicitly claim / co-register exact third-bounce predictions for `(Q, a, E_c)` cases and tell our collaborator cleanly in the PR `#102` reply!).
3. **Why-Peel Surprises D & E (`3.6e13` at `(0.9, 0.1, 30)`) + Part C Twist Share:**
   - Isolate analytically and numerically WHY the phase-2 diagnostic jumped to **`3.6 × 10^{13}`** instead of `< 100` at `(0.9, 0.1, 30)`, and WHY the twist's share exceeded `1/2` at `(0.9, 0.1, 30)` contrary to our collaborator's prediction! Is `3.6e13` a genuine coordinate/gauge/Kasner-exponent scaling law, a near-extremal denominator cancellation, or an intrinsic curvature-ratio blowup?
4. **Beyond the Critical Curve $c_1(a, Q) = 0$ (Past $a = 0.99621677$):**
   - Compute the full critical curve $c_1(a, Q) = 0$ across the sub-extremal Kerr–Newman domain $a^2 + Q^2 < 1$ to high precision (verify whether $c_1$ changes sign ONLY near extremal Kerr or along a curve terminating at some $Q_{\max}$!).
   - Derive the exact analytical scaling of $\kappa(a, Q, E_c)$ RIGHT ON the critical curve $c_1(a,Q) = 0$ (where the leading $(2/3)\sqrt{c_1/E_c}$ vanishes and $c_2$ dominates, giving $E_c^{-1/3}$ or $E_c^{-1/4}$ scaling!) AND beyond it ($c_1 < 0$), and test against exact ODE integration!

## Verification & Shipping Discipline (`Foundation-0/continuum#106` + Reply on `#102`)
1. Write clean, self-contained, zero-shared-code Python analysis & solver scripts inside `studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/` on the branch backing `Foundation-0/continuum#106` (check `gh pr view 106 --repo Foundation-0/continuum --json headRefName`!).
2. Verify determinism and exactness:
   - `3x` replay (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, zero bare `assert`s) byte-identical stdout, 0 stderr!
   - Planted-error negative controls (`>= 12/12` rejected: wrong sign of $c_1$, broken polar Jacobian, flipped twist term, missing $a=0$ Reissner-Nordstroem limit, constraint-violation injection).
   - `SHA256SUMS` covering all study deliverables (`sha256sum -c SHA256SUMS` RC=0).
3. **Mandatory External Writing Gate (`apros`, SOP-24):**
   - Read `$HOME/.agents/skills/apros/SKILL.md` before writing `README.md`, commit message, and the `#102` comment!
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` on BOTH `README.md`, the staged `#102` comment, AND the re-fetched live `#102` comment — MUST return **`0 failure(s), 0 warning(s)`**!
   - ZERO internal workflow labels (no worker IDs, SOP/LPI/CS/Track/EXP/B-tier tags), ZERO em dashes, ZERO `@`-mentions (use plain `` `orda-aska` `` without `@` or omit `@`), ZERO `/home/<user>` paths, ZERO vendor/CLI names.
   - End the `#102` comment with: `Posted via an automated research workflow on behalf of ahrazzle.`
4. Push the new commit to the `Foundation-0/continuum#106` branch, verify fresh-clone integrity, post the verified reply to `Foundation-0/continuum#102`, re-fetch the live comment and verify `apros 0/0`, clean up `$HOME/.cache/pr_stage/continuum_106_phase2/`, and write compact receipt `./OPUS16_CONTINUUM102_PHASE2_RECEIPT.md`!
