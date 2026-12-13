VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One clean, CI-green, add-only PR on aska-physical/cfrp-strengthening (branch feat/krawczyk-aci440-continuous-envelope, under tracks/exact-krawczyk-tolerance-envelope/) cross-pollinating exact-Q Krawczyk nonlinear root isolation, continuous-box interval safety certification, and a strict ASan/UBSan-clean C11 retrofit Pareto optimizer onto ACI 440.2R externally bonded CFRP reinforced-concrete beam strengthening (matching src/flexure440.py worked examples, certifying exact neutral-axis depth c* and failure-mode boundaries with zero floats, catching corner-only / float tolerance-box ductility-cliff misses, and computing exact minimum-CFRP-mass Pareto retrofit frontiers).
WHY_FRONTIER_ULTRA: ACI 440.2R CFRP flexural strengthening combines nonlinear strain compatibility, parabolic Hognestad concrete stress blocks, FRP debonding limits, and piecewise strength-reduction transitions phi(eps_t) where floating-point iteration and tolerance-box corner checks can misclassify brittle debonding/transition cliffs; constructing a zero-float exact-Q Krawczyk neutral-axis certifier, a continuous-box field-tolerance safety envelope prover with concrete interior/corner-miss witnesses, and an ASan/UBSan-clean C11 Pareto retrofit engine requires frontier structural mechanics, nonsmooth interval analysis, and strict verification engineering.
ANTI_ROTE_CONFIRMATION: Strictly add-only companion track after inspecting README.md, CONTRIBUTING.md, src/flexure440.py, tracks/, tests/, commitment/, and open PRs (including #22) to guarantee zero overlap and strict consistency with ACI 440.2R worked examples; zero copying of copyrighted ACI text/figures; delivers exact-Q Krawczyk neutral-axis & capacity proofs, planted continuous-box corner/float misclassification witnesses, exact minimum-CFRP-mass retrofit Pareto frontiers, honest scope boundaries, and 3-mode R4 + ASan/UBSan checks.

# Astra Ultra Build 43 (Orthogonal Structural Engineering Cross-Pollination — Exact-$\mathbb{Q}$ Krawczyk ACI 440.2R Neutral-Axis Isolation, Continuous-Box Tolerance Safety Envelopes & C11 CFRP Retrofit Pareto Engine): `aska-physical/cfrp-strengthening`

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/cfrp-krawczyk`
**Git Branch:** `feat/krawczyk-aci440-continuous-envelope` (checked out cleanly off `origin/main`)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B43_CFRP_STRENGTHENING_DEC12.md`

## Step 0 — Own-Terms-First & Open-PR Excavation (REQUIRED FIRST)
1. Inspect `README.md`, `CONTRIBUTING.md`, `src/flexure440.py`, `tracks/`, `tests/`, `commitment/`, `Makefile`, `.github/workflows/`, and check `gh pr list --repo aska-physical/cfrp-strengthening --state open` (including `#22`) BEFORE writing code.
2. Respect `CONTRIBUTING.md` (do NOT copy copyrighted ACI text or figures; cite section numbers cleanly; use the repo's exact evidence labels `PROVEN` / `VERIFIED` / `KNOWN` / `CONJECTURE`). Keep the entire contribution **strictly add-only** under `tracks/exact-krawczyk-tolerance-envelope/` (zero modifications to existing `src/flexure440.py`, `tracks/`, `commitment/`, or `results/`).

## Scientific Objectives (3 Coupled Exact-$\mathbb{Q}$ + Strict C11 Pillars)

### Pillar 1 — Zero-Float Exact-$\mathbb{Q}$ Krawczyk Neutral-Axis Isolation & Worked-Example Agreement
In ACI 440.2R externally bonded CFRP beam strengthening (matching the exact equations and worked examples in `src/flexure440.py`), axial equilibrium $T_s(c) + T_f(c) = C_c(c)$ for the neutral-axis depth $c$ is a nonlinear piecewise algebraic equation coupled to failure-mode selection (concrete crushing $\varepsilon_c = 0.003$ vs FRP debonding $\varepsilon_{fe} = \varepsilon_{fd}$ vs FRP rupture $\varepsilon_{fe} = \varepsilon_{fu}$), nonlinear parabolic concrete stress-block parameters $(\alpha_1(c), \beta_1(c))$, and the piecewise ductility reduction factor $\phi(\varepsilon_t) \in [0.65, 0.90]$.
1. Build an **independent zero-shared-code exact-$\mathbb{Q}$ Krawczyk interval solver & certifier** (`fractions.Fraction` interval arithmetic — zero floats!) that:
   - Certifies exact rational enclosures of the neutral-axis depth $c^*$, all strains $(\varepsilon_c, \varepsilon_s, \varepsilon_t, \varepsilon_{fe})$, failure mode, $\phi(\varepsilon_t)$, nominal moment $M_n$, design capacity $\phi M_n$, service stresses, and existing-load/fire-reserve checks,
   - Cross-checks every checked-in worked example in `src/flexure440.py` / `tests/` to strict rational agreement, proving zero rounding-induced regime misclassification!
2. Explicitly certify the **kink/nonsmooth Krawczyk obstruction** right on a regime-switch boundary (e.g., simultaneous concrete crushing + FRP debonding $\varepsilon_c = 0.003 \land \varepsilon_{fe} = \varepsilon_{fd}$, or steel yield $\varepsilon_s = \varepsilon_y$ where $dF/dc$ jumps discontinuously): show Krawczyk contraction fails cleanly across the kink and recovers via exact-$\mathbb{Q}$ two-sided piecewise splitting!

### Pillar 2 — Continuous-Box Field-Tolerance Safety Envelope Certifier (Catching Corner-Only & Float Misses!)
Real structural retrofits face continuous material and geometric tolerances: $(f'_c, f_y, E_f, t_f, \varepsilon_{bi}, d, A_s) \in \mathcal{B} \subset \mathbb{Q}^m$.
1. Build a **zero-float exact-$\mathbb{Q}$ continuous-box envelope certifier** (adaptive interval branch-and-bound + piecewise exact Krawczyk) certifying rigorous global lower bounds on $\phi M_n$ and exact failure-mode / ductility invariants across **every point** in the continuous multi-dimensional tolerance box $\mathcal{B}$.
2. Construct **concrete planted engineering failure witnesses** where:
   - **Corner-only tolerance checks** (evaluating all $2^m$ box vertices) AND/OR **naive floating-point bisection/secant solvers** report the retrofit as safe (`phi * Mn >= Mu` and tension-controlled `phi = 0.90`),
   - Yet the exact-$\mathbb{Q}$ continuous-box certifier pinpoints a concrete interior rational point $x^* \in \mathcal{B}$ that crosses into a brittle transition/debonding regime or drops below required factored moment $M_u$!

### Pillar 3 — Strict C11/ASan CFRP Retrofit Pareto Frontier Engine (`> 10^5` Designs/s)
1. Build a zero-dependency **strict C11 design-space sweep & Pareto optimizer** (`-O3 -std=c11 -Wall -Wextra -Werror`, plus `-O1 -g -fsanitize=address,undefined` clean!) sweeping feasible CFRP retrofit parameters (number of plies $n$, strip width $w_f$, fabric thickness/modulus systems, optional anchor-enhanced $\varepsilon_{fd}$ factor) under all ACI 440.2R flexural, ductility, service-stress, and unstrengthened-load limits.
2. Extract the exact **nondominated Pareto frontier** (minimum CFRP fiber cross-section / carbon mass per unit flexural gain $\Delta(\phi M_n)$ while maintaining guaranteed continuous-box safety margin!), cross-checked on every Pareto-optimal design by the independent pure-Python exact-$\mathbb{Q}$ Krawczyk certifier (0 shared code!).

## Strict Verification, Resource & Hygiene Rules
- `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, peak RSS `< 750 MiB`, wall time `< 20 min`.
- Run new tests under ALL THREE Python R4 modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (zero bare `assert`s in production/checker code!).
- Compile and run C11 code with both `-O3 -std=c11 -Wall -Wextra -Werror` and `-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer` (`0` warnings, `0` ASan/UBSan issues).
- Run existing `make verify` / `pytest` checks to confirm `0` regressions.
- Read and apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to the track `README.md` and GitHub PR title/body: **ZERO internal tracking IDs** (no `B35`, `B36`, `B38`, `B43`, `SOP-*`, `LPI-*`), **ZERO host paths**, **ZERO secrets**.
- Push branch `feat/krawczyk-aci440-continuous-envelope`, open **1 clean PR** on `aska-physical/cfrp-strengthening`. Check `gh pr checks` ONCE (do NOT loop/poll for >2 minutes if hosted GitHub runners are queued — record queued/pass status cleanly and finish!), and write a crisp receipt (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B43_CFRP_STRENGTHENING_DEC12.md`.
