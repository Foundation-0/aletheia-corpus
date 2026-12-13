VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One clean, CI-green, add-only PR on Moissanite-Labs/hone (branch feat/exact-quant-stability-cayley-gap, under studies/exact-quant-stability-cayley-gap/) cross-pollinating exact-Q continuous-box Schur-Cohn/Hermite stability certification, exact-Q Krawczyk nonlinear fixed-point & bifurcation isolation, upper-spectral-endpoint (C=(mM-T)/(MS-m)) Cayley/Schreier mixing-gap bounds, and a strict ASan/UBSan-clean C11 screening engine onto Hone's compact SRAM-resident iterative statistical refinement and finite-state Cayley architecture (catching quantization-box interior blowup misses where FP32 center and all box corners appear stable).
WHY_FRONTIER_ULTRA: Quantizing an iterative refinement or recurrent state-space engine into low-bit SRAM-resident weights introduces continuous rounding-box perturbations where center and corner spectral-radius checks can miss interior unit-circle stability violations and fold/period-doubling bifurcations; building an exact-Q continuous-box Schur-Cohn/Hermite stability certifier, an exact-Q Krawczyk nonlinear attractor and bifurcation isolator, upper-spectral-endpoint Cayley/Schreier mixing-gap lower bounds without dense eigensolves, and an ASan/UBSan-clean C11 multi-million-box/s engine requires frontier control/spectral theory, real algebraic geometry, and strict zero-float verification engineering.
ANTI_ROTE_CONFIRMATION: Strictly add-only companion study after inspecting README.md, docs/, lean/, site/, workflows, and open PRs (including PR #12) to guarantee zero overlap; delivers concrete corner-stable/interior-unstable quantization-box blowup witnesses, exact-Q unfolded fold/period-doubling bifurcation proofs under bit-width coarsening, strictly sharper exact-Q Cayley/Schreier spectral-gap lower bounds with sharpness/saturation boundaries, and full 3-mode R4 + ASan/UBSan verification.

# Astra Ultra Build 44 (Flagship ML Engine Cross-Pollination — Exact-$\mathbb{Q}$ Quantization-Box Stability, Nonlinear Iterative-Refinement Krawczyk Attractors & Upper-Endpoint Cayley Mixing Gaps): `Moissanite-Labs/hone`

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/hone-exact-stability`
**Git Branch:** `feat/exact-quant-stability-cayley-gap` (checked out cleanly off `origin/main`)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B44_HONE_QUANT_STABILITY_DEC12.md`

## Step 0 — Own-Terms-First & Open-PR Excavation (REQUIRED FIRST)
1. Inspect `README.md`, `docs/`, `lean/`, `.github/workflows/`, and check `gh pr list --repo Moissanite-Labs/hone --state open` BEFORE writing code.
2. Keep the entire contribution **strictly add-only** under `studies/exact-quant-stability-cayley-gap/` (plus a minimal path-filtered CI workflow ONLY if existing workflows do not test `studies/`; zero edits to existing `README.md`, `docs/`, `lean/`, or `site/`).

## Scientific Objectives (3 Coupled Exact-$\mathbb{Q}$ + Strict C11 Pillars)

### Pillar 1 — Continuous-Box Exact-$\mathbb{Q}$ Quantization-Rounding-Box Schur–Cohn Stability Certifier
Compact SRAM-resident iterative refinement blocks $s_{t+1} = A(\theta) s_t + b$ quantized to low bit-widths induce a continuous parameter-error box $\theta \in \mathcal{B}_\Delta = \theta_0 + [-\Delta/2, +\Delta/2]^p$. Checking stability ($\rho(A(\theta)) < 1$) only at the FP32 center $\theta_0$ or at the $2^p$ box vertices is mathematically unsound for coupled non-normal transition matrices!
1. Formulate exact rational **Schur–Cohn / Bilinear-Transformed Hermite / Jury positivity matrices** on the characteristic polynomial $p(z; \theta) = \det(zI - A(\theta))$ so $\rho(A(\theta)) < 1$ is certified **purely algebraically over $\mathbb{Q}$** without computing a single floating-point eigenvalue!
2. Build a **zero-float exact-$\mathbb{Q}$ continuous-box stability certifier** over continuous quantization boxes $\mathcal{B}_\Delta$ that either:
   - Certifies **globally contractive BIBO stability** across EVERY parameter realization inside $\mathcal{B}_\Delta$ (with an explicit certified spectral-radius margin $\rho(A(\theta)) \le 1 - \delta$), OR
   - Exhibits an explicit **exact-$\mathbb{Q}$ interior blowup witness** $\theta^* \in \mathcal{B}_\Delta$ with certified unit-circle violation ($\rho(A(\theta^*)) > 1$).
3. Construct **planted adversarial quantization-box misses**: concrete coupled 2D/3D/4D iterative refinement transition blocks where the FP32 center $\theta_0$, **ALL $2^p$ quantization-box corners**, AND uniform $16^2/32^2/64^2$ discrete grids pass $\rho < 1$, yet the exact-$\mathbb{Q}$ continuous-box certifier + C11 bisector catches an interior unstable pocket where $\rho(A(\theta^*)) > 1$!

### Pillar 2 — Exact-$\mathbb{Q}$ Krawczyk Isolation of Nonlinear Iterative-Refinement Attractors & Quantization Bifurcations
For nonlinear gated / rational-activation iterative refinement maps $s_{t+1} = F_\theta(s_t)$ (e.g., Padé / rational-tanh / quotient-normalized refinement maps on low-dimensional hidden states):
1. Build an **independent zero-shared-code exact-$\mathbb{Q}$ Krawczyk fixed-point & Schur-stability verifier** (`fractions.Fraction` interval arithmetic) that isolates and certifies:
   - Distinct real fixed points $s^* = F_\theta(s^*)$ (proving pairwise disjointness and exact stability inertia: attracting vs repelling vs saddle fixed points, separating unique-contraction inference regimes from multi-stable hysteresis regimes!),
   - **Exact-$\mathbb{Q}$ unfolded fold & period-doubling bifurcation thresholds** as quantization scale/gain varies (explicitly verifying the simple-root Krawczyk obstruction right at the bifurcation where $\det(I - DF_\theta) = 0$ or $\det(I + DF_\theta) = 0$, and rescuing it cleanly via the augmented unfolded system!).

### Pillar 3 — Upper-Spectral-Endpoint Cayley/Schreier Mixing-Gap Bounds + Strict C11/ASan Screening Engine
1. Transfer the universal upper-spectral-endpoint operator $(D - gG)(MG - D) \ge 0 \implies C = \frac{mM - T}{MS - m}$ to **Cayley and Schreier state-transition Laplacians** $L = \sum_c L_c$ for finite-group / product-group state machines (complementing finite-state algebraic memory/hash engines in `hone`!):
   - Certify exact-$\mathbb{Q}$ lower bounds on the spectral gap $\lambda_2(L)$ strictly sharper than standard Weyl/Cheeger/one-endpoint bounds on concrete Cayley & Schreier graphs (including coupled/product graphs and coset-block decompositions),
   - Explicitly test sharpness, exact attainment, and planted invalid-$M$ refusal (Law 4 honest scope!).
2. Build a zero-dependency **strict C11 high-throughput engine** (`-O3 -std=c11 -Wall -Wextra -Werror`, plus `-O1 -g -fsanitize=address,undefined` clean!) performing multi-million-box/s continuous-box Schur–Cohn stability subdivision and Krawczyk fixed-point refinement, cross-checked byte-for-byte against the independent pure-Python exact-$\mathbb{Q}$ verifier!

## Strict Verification, Resource & Hygiene Rules
- `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, peak RSS `< 750 MiB`, wall time `< 20 min`.
- Run new tests under ALL THREE Python R4 modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (zero bare `assert`s in production/checker code!).
- Compile and run C11 code with both `-O3 -std=c11 -Wall -Wextra -Werror` and `-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer` (`0` warnings, `0` ASan/UBSan issues).
- Read and apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to the study `README.md` and GitHub PR title/body: **ZERO internal tracking IDs** (no `B26`, `B34`, `B35`, `B36`, `B41`, `B44`, `SOP-*`, `LPI-*`), **ZERO host paths**, **ZERO secrets**.
- Push branch `feat/exact-quant-stability-cayley-gap`, open **1 clean PR** on `Moissanite-Labs/hone`. Check `gh pr checks` ONCE (do NOT loop/poll for >2 minutes if hosted GitHub runners are queued — record queued/pass status cleanly and finish!), and write a crisp receipt (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B44_HONE_QUANT_STABILITY_DEC12.md`.
