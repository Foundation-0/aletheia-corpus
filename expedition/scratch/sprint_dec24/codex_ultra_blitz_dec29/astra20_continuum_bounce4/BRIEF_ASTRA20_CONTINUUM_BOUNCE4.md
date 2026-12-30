# Frontier GR / Mathematical Physics Strike — `Foundation-0/continuum` Bounce 4: High-Spin Kerr–Newman Clock-Wall Third Bounce & Analytic Universality Proof

## Context & Exact Peer Bottleneck
We are in an active, rigorous scientific ping-pong collaboration on `Foundation-0/continuum` (`PR #102` by `orda-aska`, `PR #106` by `ahrazzle`).

Read these two local reference sources first:
1. Our latest `#106` Bounce-3 deliverables and solver:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus20_continuum102_third_bounce/`
2. The exact read-only excavation of `orda-aska`'s latest commit `d5c6033c` (`08:08Z`) on `PR #102`:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/excavation_dec30_0852z/EXCAVATION_DIGEST.md`

You may also inspect `PR #102`'s exact code (`THIRD_BOUNCE_CHECK.md`, `verify_third_bounce.py`, and solver files) read-only via `gh api` or a read-only clone inside your working directory if needed (DO NOT write to GitHub or push anything — a separate shipper will handle PR updates after review).

**What `orda-aska` just proved & where they hit a wall (`d5c6033c`):**
- On `(Q, a, E_c) = (0.9, 0.1, 30)`, `orda-aska` froze grid motion past phase `2.001` and independently confirmed **ALL SEVEN predictions (`T1`–`T7`) of `#106`** through the third bounce (`0.04%` grid convergence in `|Ric_3|`, `4e-6` constraint error, pole rates at phase `2.5` over $\sqrt{E_c}$ matching $(0.40825, 0.40825, -0.81650) = (1/\sqrt{6}, 1/\sqrt{6}, -2/\sqrt{6})$!).
- **THE WALL:**
  1. `(0.5, 0.5, 100)` stalled before phase `2` on `800/1120` points.
  2. High-spin `(0.2, 0.9, 100)` stalled at phase `2 - 10^{-11}` — `orda-aska` explicitly wrote that their code cannot get through and stopped running it.
  3. `orda-aska` highlighted two open scientific gaps:
     - **Gap A (Spin vs Charge Universality):** Does high-spin `(0.2, 0.9, 100)` (and intermediate `(0.5, 0.5, 100)`) behave identically to charge-dominated `(0.9, 0.1, 30)` at the third bounce, or does spin introduce a qualitatively different twist/curvature wall obstruction?
     - **Gap B (Analytic Proof, Not One-Case Calculation):** Why do the third-bounce shear ratios lock to $(1/\sqrt{6}, 1/\sqrt{6}, -2/\sqrt{6})$, why does each bounce make the interior exponentially larger and emptier ($|\text{Ric}_3|/E_c \to 0$, light/$E_c \to 0$, cross-section exploding), AND what exact analytical mechanism causes `orda-aska`'s naive phase-coordinate grid to stall at `2 - 10^{-11}` for high spin?

## Mission (Pure CPU, Zero GPU, Zero Lean, Zero GitHub Writes)
Deliver a decisive, airtight **Bounce-4** mathematical + computational breakthrough across THREE concrete axes:

### Axis 1 — Diagnose & Cure the Phase-2 High-Spin Stiffness Wall (`(0.5, 0.5, 100)` & `(0.2, 0.9, 100)`)
1. Diagnose analytically WHY standard integration stalls at `phase -> 2 - 10^{-11}` for high-spin `(0.2, 0.9, 100)` (and before phase 2 for `(0.5, 0.5, 100)`): isolate the exact asymptotic blowup / coordinate stiffness / step-size collapse near the inner-horizon / bounce-2 transition!
2. Design a **regularized coordinate / invariant formulation** (e.g., exact log-lapse / clock-time reparametrization, analytic matched-asymptotic handoff, or exact stiffness-free high-order implicit/adaptive integration on fixed spatial grids) that integrates BOTH `(0.5, 0.5, 100)` AND high-spin `(0.2, 0.9, 100)` (plus an extreme-spin test e.g. `(0.1, 0.95, 100)` or `(0.0, 0.9, 100)` pure Kerr if regular!) cleanly across phase `2.0 -> 3.0` (through the entire third bounce AND beyond!).
3. Enforce **strict convergence & BOTH constraint readings**:
   - Multi-resolution grid convergence (`N` vs `2N` or `1.4N`) strictly `< 1%` (aim for `< 0.1%`!) on EVERY observable in `T1`–`T7`, including `|Ric_3|`, twist share `T4`, cross-section `T6`, and closed-form deviation `T7`.
   - Report **BOTH** momentum-constraint normalizations transparently (energy-term normalization AND self-term normalization, explaining the exact mathematical reason why self-normalized momentum error is `O(1)` when the exact physical momentum flux vanishes at symmetry / Kasner decoupling!).
   - Explicitly test whether **spin and charge behave alike** at the third bounce (or if high spin produces a measurable twist-share / Kasner-angle shift — report the exact honest finding with zero confirmation bias!).

### Axis 2 — Analytic Proof of Multi-Bounce Universality & Kasner Fixed Point
Derive a rigorous, self-contained mathematical theorem (proved cleanly in `ASTRA20_CONTINUUM_BOUNCE4_REPORT.md` and checked symbolically/rationally in exact arithmetic via `verify_bounce4.py`!) establishing:
1. **Exact Clock-Wall Kasner Attractor:** Why the constrained clock-wall interior equations ($\sigma^2 \le E_c$, axisymmetric Bianchi/Gowdy-like slicing) force the principal expansion rates normalized by $\sqrt{E_c}$ at the bounce peak to satisfy $\sum \lambda_i = 0$ (or exact constraint relation) and $\sum \lambda_i^2 = 1$, locking axisymmetric bounce peaks onto $(1/\sqrt{6}, 1/\sqrt{6}, -2/\sqrt{6})$ (or exact formula for arbitrary bounce $k \ge 2$)!
2. **Exact Exponential Emptying Law across Bounces $k \to k+1$:** Derive the explicit closed-form scaling map relating bounce $k$ to bounce $k+1$ (cross-section growth factor, $|\text{Ric}_3|/E_c$ suppression exponent, twist-share suppression exponent, and electromagnetic / light-flux suppression exponent as functions of $(Q, a, E_c)$), and prove whether a **4th bounce** (and infinite bounce chain vs asymptotic de Sitter / Kasner limit!) occurs under the same clock wall, giving exact quantitative falsifiable predictions (`F1`–`F6`) for `orda-aska` to independently test!
3. **Exact Stiffness Exponent Theorem:** Derive the exact asymptotic formula explaining why naive phase-time stepping hits $2 - 10^{-11}$ on `(0.2, 0.9, 100)` and predicting the exact stall distance $2 - \phi_{\text{stall}}(Q, a, E_c)$ as a function of spin $a$ and charge $Q$!

### Axis 3 — Standalone Exact + Numerical Verification & Adversarial Mutations
1. Write a clean, self-contained, zero-bare-`assert` verification script `verify_bounce4.py` (pure Python stdlib + optional numpy/scipy if strictly needed for PDE solves, with all analytic algebraic/rational identities checked in pure stdlib `Fraction` / `int`!).
2. Run `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on the verification replay and record the byte-identical SHA-256 digest.
3. Include an adversarial negative-control / mutation suite (`>= 60` mutations: flipping constraint signs, perturbing Kasner exponents, violating $\sigma^2 \le E_c$, corrupting convergence ratios, breaking twist/Ricci suppression inequalities, corrupting exact rational identities) achieving **100% kill rate (0 survivors)**.

## Deliverables
Write inside your current working directory:
1. `solver_bounce4.py` — regularized high-spin Kerr–Newman clock-wall solver cleanly crossing `(0.9, 0.1, 30)`, `(0.5, 0.5, 100)`, and `(0.2, 0.9, 100)` (plus any extra spin-extreme case tested) with multi-grid convergence & dual constraint diagnostics.
2. `verify_bounce4.py` — standalone verifier + `>= 60` adversarial mutations (`3x R4` byte-identical, zero bare `assert`s).
3. `BOUNCE4_RESULTS.json` & `SHA256SUMS`.
4. `ASTRA20_CONTINUUM_BOUNCE4_REPORT.md` — complete mathematical proof, stiffness diagnosis, side-by-side table of `(0.9, 0.1, 30)`, `(0.5, 0.5, 100)`, and `(0.2, 0.9, 100)` across `T1`–`T7` and `F1`–`F6`, honest scope boundaries, and falsifiable next-bounce predictions ready for `orda-aska` to verify independently!
