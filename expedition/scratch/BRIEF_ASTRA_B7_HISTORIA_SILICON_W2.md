# Astra Build 7 (`DISCOVERY_FRAMEWORK`): Dead-Branch-to-Silicon Wave 2 — C11 Implicit-Law `PGL(3)` Nomography, Arabic Stereographic Planisphere $S^2$ Charts & 1950s Bell Labs Predictive KV Coding

VALUE_GATE_CATEGORY: DISCOVERY_FRAMEWORK
TANGIBLE_DELIVERABLE: One condensed PR on Foundation-0/hist0ria (feat/dead-branch-silicon-wave2) delivering three executable C11/Python Dead-Branch-to-Silicon benchmarks with exact reference oracles and honest win-or-obstruction verdicts: (1) C11 PGL(3) projective nomography vs 2D LUTs and Newton-Raphson on implicit transcendental laws (Colebrook-White, Kepler, Shockley), (2) Arabic stereographic dual-hemisphere planisphere charts vs equirectangular/cubed-sphere grids on S^2/SO(3) spherical queries, and (3) 1950s Bell Labs closed-loop DPCM/LPC predictive coding vs direct/Hadamard RTN on correlated sequential KV/activation streams.
WHY_FRONTIER_ULTRA: Turning 1899 projective nomography onto implicit transcendental engineering equations that lack closed forms (testing real C11 L1-cache latency vs Newton-Raphson), evaluating medieval conformal stereographic charts against modern spherical discretizations under polar singularities, and testing 1950s Bell Labs predictive coding against modern token-wise KV quantization with exact innovation-floor bounds requires frontier numerical analysis, conformal geometry, signal processing, and systems benchmarking.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero historical romanticism; executes the next two named historical hunts plus pushes our verified PGL(3) nomography win into actual C11 silicon speed against iterative solvers.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria-wave2` on fresh branch `feat/dead-branch-silicon-wave2` off `origin/main` (`Foundation-0/hist0ria`). Do NOT modify `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria` or open duplicate PRs on existing PR #5.
- **Host Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), peak RAM strictly `< 1.5 GiB`, total test + benchmark runtime `< 60s`. Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `python3 -I -B`, portable C11 (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean).
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero internal workflow IDs (`LPI-*`/`SOP-*`/`Track S*`/`F9`), natural prose on PR/README/code.
- **Inspect Existing Code First:** Check `Foundation-0/hist0ria` `main` layout and CI workflow in `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria-wave2` so the new `benchmarks_wave2/` module integrates cleanly and passes all 3 CI modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Core Scientific & Engineering Deliverables (Strict Win-or-Obstruction Discipline)
1. **Benchmark W2-1 — C11 `PGL(3)` Projective Nomography (1899) on Implicit Transcendental Laws (No Closed Form!):**
   - Previous verification showed `PGL(3)` projective nomograms beat matched L1-cache 2D LUTs by `>= 2,181x` in accuracy, while explicit formulas won when cheap. Now test **three genuinely implicit 3-variable laws that have NO closed-form algebraic evaluation**:
     - **(a) Colebrook–White Turbulent Pipe Friction** ($\frac{1}{\sqrt{f}} + 2\log_{10}(\frac{\varepsilon/D}{3.7} + \frac{2.51}{\mathrm{Re}\sqrt{f}}) = 0$, exact Massau rank-3 Soreau determinant check!),
     - **(b) Kepler's Orbital Equation** ($M = E - e\sin E$ over $e \in [0, 0.9]$, $M \in [0, \pi]$ — test exact Massau rank-3 structure: $M \cdot 1 - E \cdot 1 + e \cdot \sin E = 0$ is STRICTLY rank-3!),
     - **(c) Non-Nomographic Implicit Control** (a coupled implicit law of genuine Massau rank `>= 4`, proving exact obstruction!).
   - Compile portable **C11 (`-O3 -Wall -Wextra -Werror`)** evaluators and pit:
     1. **C11 `PGL(3)` Projective Nomogram** (1D scale tables fitting inside `4/16/32 KiB` L1 cache + exact projective line-intersection/secant root step),
     2. **C11 2D Bilinear / Bicubic LUT** at **matched `4/16/32 KiB` L1-cache byte budget**,
     3. **C11 Iterative Newton-Raphson / Halley** solver to matched accuracy (`1e-6`, `1e-9`, `1e-12`).
   - Kill-gate: Report BOTH **max-abs error** AND **C11 ns/query throughput** against 2D LUTs AND Newton-Raphson on all `4/16/32 KiB` budgets, honestly calling `WIN` or `OBSTRUCTION` on each law!

2. **Benchmark W2-2 — Arabic Stereographic Planisphere Coordinates (Al-Bīrūnī / Al-Farghānī Conformal $S^2 \to \mathbb{R}^2$) vs Equirectangular & Cubed-Sphere Grids:**
   - Implement exact **dual-hemisphere stereographic planisphere charts** (North/South conformal charts $\zeta = \frac{x + iy}{1 \pm z}$ with exact Möbius inversion & analytic metric factor $\lambda = \frac{2}{1 + |\zeta|^2}$) against **matched-memory equirectangular `(theta, phi)`** AND **gnomonic cubed-sphere** grids across equal memory budgets (`4/16/32 KiB` / equal total grid points).
   - Benchmark on three concrete $S^2 / SO(3)$ operators:
     - **(a) Polar-cap & global smooth harmonic interpolation** ($Y_\ell^m$ spherical harmonics up to $\ell = 12$),
     - **(b) Discrete spherical Laplacian / conformal angle preservation** (exact Cauchy-Riemann isotropy metric!),
     - **(c) Geodesic / spherical kernel attention dot-products** ($\exp(\beta \langle x_i, x_j \rangle)$ over $S^2$).
   - Kill-gate: Quantify exact polar-zone & global max/RMS error ratios and conformality distortion vs BOTH equirectangular AND cubed-sphere — honestly flagging where stereographic dominates (polar isotropy / conformal PDEs) AND where cubed-sphere or equirectangular wins (equatorial area uniformity / global quadrature)!

3. **Benchmark W2-3 — 1950s Bell Labs Predictive Coding (Oliver / Cutler / Elias DPCM & LPC) vs Direct & Hadamard-Rotated Quantization on Sequential KV / Residual Streams:**
   - Implement **closed-loop DPCM** (1st/2nd/p-th order causal linear predictor with **quantizer-in-the-loop** eliminating open-loop drift!) AND **open-loop DPCM** (negative control showing drift blowup!) vs **direct uniform/RTN quantization** AND **Walsh-Hadamard rotated RTN** at **matched bit budgets (`2`, `3`, `4` bits/element)** across synthetic realistic sequential tensor streams:
     - **(a) Correlated Smooth/AR Token Residual & Value Trajectories** ($\rho \in \{0.5, 0.85, 0.95, 0.99\}$),
     - **(b) RoPE-Modulated Key Streams** (known deterministic rotary phase shift $R_{\Delta t}$ compensated BEFORE predictive differencing — exact RoPE-aware DPCM!),
     - **(c) White / High-Entropy Gaussian Control** (proving the exact Shannon innovation floor where DPCM MUST lose or tie!).
   - Kill-gate: Report exact **SNR (dB)**, relative L2 error, attention-logit distortion, C11/Python throughput, and exact correlation crossover $\rho^*$ where Bell Labs closed-loop DPCM beats BOTH direct RTN and Hadamard-RTN by **`>= +3 dB`** (or honest `OBSTRUCTION` if Hadamard-RTN wins!).

## Verification & Condensed PR
- Run all existing + new tests in 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in library code), C11 `-O3 -Wall -Wextra -Werror` + ASan/UBSan clean, and `$HOME/.local/bin/aletheia audit-check --safety-scan .` (`PASS`, `0` secrets, `0` host paths, `WEIGHTS=0`).
- Commit cleanly on `feat/dead-branch-silicon-wave2`, push to `origin`, and open **ONE condensed PR** on `Foundation-0/hist0ria`.

## Deliverable
- Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B7_HISTORIA_W2_DEC12.md` with: PR URL + commit SHA, exact quantitative WIN/OBSTRUCTION tables for W2-1 (Colebrook-White & Kepler C11 ns/query + error vs 2D LUT & Newton-Raphson), W2-2 (stereographic vs equirectangular vs cubed-sphere polar/global/conformal metrics), W2-3 (closed-loop DPCM vs RoPE-DPCM vs RTN vs Hadamard-RTN dB & crossover $\rho^*$), and 3-mode + ASan/UBSan + `audit-check` verdicts.
