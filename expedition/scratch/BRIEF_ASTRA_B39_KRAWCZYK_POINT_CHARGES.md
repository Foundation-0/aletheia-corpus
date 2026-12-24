VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One clean, CI-green, add-only PR on Foundation-0/point-charges (branch feat/krawczyk-riesz-critical-points, under studies/krawczyk-riesz-critical-points/) cross-pollinating high-throughput C11 multi-start quotient-Newton + zero-float exact-Q Krawczyk interval root isolation & Morse-index certification onto Thomson / Riesz critical configurations on S^2, S^3, and S^5 (certifying distinct isolated real local minima, index-1/2 transition-state saddles, exact rational energy-ordering gaps between near-degenerate competing configurations, and exact-Q Morse-index s-bifurcations where symmetric configurations flip from local min to saddle as Riesz exponent s varies).
WHY_FRONTIER_ULTRA: Standard Thomson and Riesz spherical energy catalogs rely on floating-point optimization that cannot prove isolated existence, pairwise distinctness modulo O(d) x S_N, exact Morse index, or exact energy ordering of near-degenerate competing equilibria; constructing an exact-Q quotient-gauge Krawczyk interval certifier paired with an ASan/UBSan-clean C11 multi-start stationary-point explorer and exact-Q Morse-bifurcation detector across S^2, S^3, and S^5 requires frontier geometric analysis, spectral/Morse theory, and zero-float interval algebra.
ANTI_ROTE_CONFIRMATION: Strictly add-only companion study after inspecting existing studies/, certify.py, ia.py, and open PRs (#36, #37) to guarantee zero overlap; focuses on genuine multi-equilibrium exact-Q Krawczyk certification (including non-symmetric competing local minima and low-index saddles for N>=10..20 on S^2 plus S^3/S^5 Riesz critical configurations), exact rational separation of competing energies, exact-Q Riesz s-bifurcation witnesses, honest obstruction reporting where continuous symmetry degeneracies require quotient gauge refinement, and full 3-mode R4 + ASan/UBSan checks.

# Astra Ultra Build 39 (Cross-Pollination — Exact-$\mathbb{Q}$ Krawczyk Root Isolation & Morse Certification on Spherical Riesz / Thomson Equilibria): `Foundation-0/point-charges`

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/point-charges-krawczyk`
**Git Branch:** `feat/krawczyk-riesz-critical-points` (checked out cleanly off `origin/main`)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B39_KRAWCZYK_POINT_CHARGES_DEC12.md`

## Step 0 — Own-Terms-First & Open-PR Excavation (REQUIRED FIRST)
1. Inspect `README.md`, `NOTE.md`, `charges.py`, `certify.py`, `ia.py`, `studies/`, `tests/`, `.github/workflows/`, and check `gh pr list --repo Foundation-0/point-charges --state open` (including `#36` and `#37`) BEFORE writing code.
2. Keep the entire contribution **strictly add-only** under `studies/krawczyk-riesz-critical-points/` so there is zero conflict with `main` or open PRs.

## Scientific Objective (Direct Exact-Operator Transfer of Exact-$\mathbb{Q}$ Krawczyk + C11 Multi-Start Homotopy)
Transfer the exact-$\mathbb{Q}$ Krawczyk multivariate real-root isolation & stiffness/inertia engine directly onto the **Riesz $s$-energy / logarithmic / Coulomb (Thomson) stationary-point problem** on $(S^{d-1})^N / SO(d)$:

### Pillar 1 — Exact-$\mathbb{Q}$ Quotient-Gauge Krawczyk Certifier for Spherical Critical Points (Minima AND Saddles!)
1. Formulate the tangent-space stationarity equations $\nabla_{\mathrm{tan}} E_s(x_1,\dots,x_N) = 0$ on $(S^{d-1})^N$ modulo $SO(d)$ using a clean **exact-rational gauge-fixing chart** (e.g., pinning $x_1 = e_d$, constraining $x_2$ to a half-plane, and stereographic/Cayley rational coordinates on $S^{d-1}$ so all distances squared $\|x_i - x_j\|^2$ and integer-even $s = 2k$ or log-energy gradients/Hessians are **pure rational functions with zero square roots**, OR exact rational-interval square-root enclosures for Coulomb $s=1$!).
2. Build an **independent zero-shared-code exact-$\mathbb{Q}$ Krawczyk interval verifier** (`fractions.Fraction` interval arithmetic — zero floats!) that takes rational candidate boxes and rigorously certifies:
   - **Existence & local uniqueness** of an exact real critical point $X^* \in B$ via the Krawczyk contraction test $K(B) \subset \operatorname{int}(B)$ (`max_row_norm < 1`),
   - **Pairwise distinctness modulo $O(d) \times S_N$** via exact rational interval enclosures of permutation- and orthogonal-invariant distance-squared / Gram spectrum fingerprints (proving two configurations cannot be congruent under any rotation/reflection/relabeling!),
   - **Exact Morse index $(n_-, n_0, n_+)$** via exact rational interval Sylvester / Bunch–Kaufman / Gershgorin-certified inertia of the reduced tangent Hessian (proving rigorously whether each certified configuration is a strict local minimum $n_- = 0$, a transition-state index-$1$ saddle $n_- = 1$, or higher-index saddle!),
   - **Exact certified energy ordering** between competing distinct local minima (e.g., for $N \in \{12, 15, 16, 17, 18, 19, 20\}$ on $S^2$ under logarithmic / $s=2$ / Coulomb $s=1$ Riesz potentials, certifying strict $E(X_1^*) < E(X_2^*)$ with zero float trust!).

### Pillar 2 — High-Throughput C11 Multi-Start Quotient-Newton Critical-Point Explorer
1. Build a fast, zero-dependency **strict C11 explorer** (`-O3 -std=c11 -Wall -Wextra -Werror`, plus `-fsanitize=address,undefined` clean!) running multi-start damped tangent-Newton / eigenvector-following on $(S^{d-1})^N / SO(d)$ to discover distinct real local minima AND index-$1$/$2$ transition-state saddles across:
   - $S^2$ Coulomb ($s=1$), logarithmic, and harmonic ($s=2$) energies for $N = 5..20$ (targeting the celebrated multi-minima cases $N = 15, 16, 17, 18, 19, 20$ where competing local minima sit within $10^{-5}..10^{-7}$ in energy!),
   - Higher-dimensional $S^3$ ($N = 6, 8, 10, 12, 16$) and $S^5$ ($N = 12$) Riesz configurations!
2. Feed the discovered rationalized seeds directly into the independent pure-Python exact-$\mathbb{Q}$ Krawczyk verifier and report the exact certified catalog (`N`, `d`, `s`, certified distinct minima count, certified distinct saddle count, exact rational energy-gap witness, and throughput in starts/s).

### Pillar 3 — Exact-$\mathbb{Q}$ Riesz $s$-Bifurcation & Degeneracy Obstruction Analysis
1. Use the exact-$\mathbb{Q}$ Krawczyk + Hessian-inertia engine to certify **exact Riesz-exponent $s$-intervals where a symmetric equilibrium undergoes a Morse-index transition** (e.g., $N=5$ triangular bipyramid vs square pyramid on $S^2$, $N=7$/$8$/$10$/$12$ on $S^2$, and $S^3$ multi-orbit equilibria), proving strictly $n_-(s_{\mathrm{lo}}) \neq n_-(s_{\mathrm{hi}})$ across the bifurcation!
2. Honestly identify and certify **exact continuous-symmetry / degeneracy obstructions** (e.g., non-isolated $SO(2)$-rotational orbit families where the reduced Jacobian has an exact null mode and Krawczyk contraction MUST fail until the extra quotient coordinate is fixed — verified with an explicit planted negative control!).

## Strict Verification, Resource & Hygiene Rules
- `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, peak RSS `< 750 MiB`, wall time `< 20 min`.
- Run new tests under ALL THREE Python R4 modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (zero bare `assert`s in production/verifier code!).
- Compile and run C11 code with both `-O3 -std=c11 -Wall -Wextra -Werror` and `-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer` (`0` warnings, `0` ASan/UBSan issues).
- Ensure zero regressions on existing repo tests (`pytest` / `certify.py` checks).
- Read and apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to the study `README.md` and GitHub PR title/body: **ZERO internal tracking IDs** (no `B36`, `B39`, `B31`, `SOP-*`, `LPI-*`), **ZERO host paths**, **ZERO secrets**.
- Push branch `feat/krawczyk-riesz-critical-points`, open **1 clean PR** on `Foundation-0/point-charges`, verify CI checks (`0` failures), and write a crisp receipt (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B39_KRAWCZYK_POINT_CHARGES_DEC12.md`.
