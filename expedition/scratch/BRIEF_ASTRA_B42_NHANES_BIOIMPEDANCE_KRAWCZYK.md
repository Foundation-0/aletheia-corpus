VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One clean, CI-green, add-only PR on Foundation-0/nhanes-bioimpedance (branch feat/krawczyk-robust-cole-passivity, under studies/krawczyk-robust-cole-passivity/) cross-pollinating exact-Q Krawczyk nonlinear root isolation, high-breakdown outlier-resistant refitting, exact-Q continuous-box Herglotz-Nevanlinna/Kramers-Kronig passivity certification, and a strict ASan/UBSan-clean C11 multi-start Cole/Debye bioimpedance engine onto 50-frequency whole-body bioimpedance spectra (explicitly matching the repository's Xitron Hydra 4200 schema, pilot checks, and Holm-corrected null controls).
WHY_FRONTIER_ULTRA: Refitting 50-frequency Cole and multi-dispersion bioimpedance spectra reliably across corrupted/hooked sweeps where standard CDC nonlinear least squares fails or converges to unphysical/spurious minima requires combining exact-Q Krawczyk stationarity and Hessian-inertia certification, continuous-box rational passivity verification across continuous frequency bands, high-breakdown robust estimation under 10-25% frequency spikes, and strict C11 numerical engineering.
ANTI_ROTE_CONFIRMATION: Strictly add-only companion study after inspecting AGENTS.md, README.md, commitment/, scripts/, pilot/, tests/, and open PRs to respect all preregistered commitments and avoid overlap; zero fabricated participant records; runs on checked-in repo fixtures/pilot benchmarks and controlled synthetic Xitron-50-frequency adversarial/null stress suites (catching planted discrete-frequency passivity misses, local-minimum traps, and 25% spike corruption where float LM breaks down), with 3-mode R4 + ASan/UBSan + CI verification.

# Astra Ultra Build 42 (Orthogonal Life-Sciences Cross-Pollination — Exact-$\mathbb{Q}$ Krawczyk Cole Isolation, High-Breakdown Refitting & Continuous-Box Passivity Certification): `Foundation-0/nhanes-bioimpedance`

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/nhanes-bio-krawczyk`
**Git Branch:** `feat/krawczyk-robust-cole-passivity` (checked out cleanly off `origin/main`)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B42_NHANES_BIOIMPEDANCE_DEC12.md`

## Step 0 — Own-Terms-First, Commitment Check & Open-PR Excavation (REQUIRED FIRST)
1. Inspect `AGENTS.md`, `CLAUDE.md`, `README.md`, `commitment/`, `scripts/`, `pilot/`, `tests/`, `Makefile`, `.github/workflows/`, and check `gh pr list --repo Foundation-0/nhanes-bioimpedance --state open` BEFORE writing any code.
2. Respect every rule in the repo's `AGENTS.md` and `commitment/` strictly! Keep the contribution **strictly add-only** under `studies/krawczyk-robust-cole-passivity/` (zero edits to existing `commitment/`, `scripts/`, `pilot/`, or `results/`). Do **NOT** fabricate NHANES participant records or scrape external network endpoints — operate strictly on checked-in repo fixtures/pilot data (if present) and explicitly labelled controlled synthetic Xitron Hydra 4200 50-frequency (`5 kHz..1 MHz`) adversarial/null benchmarks!

## Scientific Objectives (3 Coupled Exact-$\mathbb{Q}$ + Strict C11 Pillars)

### Pillar 1 — Exact-$\mathbb{Q}$ Krawczyk Isolation & Hessian-Inertia Certification of Cole / Multi-Debye Normal Equations
Standard float Levenberg–Marquardt (like CDC's nonlinear least-squares fit of Xitron 4200 50-frequency bioimpedance sweeps) silently fails on ill-conditioned spectra (`305` CDC "could not be fit", `602` degraded) or settles in spurious local minima / boundary ridges.
1. Formulate exact-rational normal equations $\nabla_\theta L(\theta) = 0$ for canonical **1-Debye / 2-Debye rational bioimpedance circuits** and **exact rational-approximant Cole-with-hook ($R_0, R_\infty, \tau, \alpha, T_d$) models** across the exact 50 Xitron Hydra 4200 frequencies (`5 kHz..1 MHz`).
2. Build an **independent zero-shared-code exact-$\mathbb{Q}$ Krawczyk interval verifier** (`fractions.Fraction` interval arithmetic, zero floats!) that certifies:
   - Existence & local uniqueness of isolated stationary parameter vectors $\theta^*$ inside tight rational boxes,
   - **Exact Hessian inertia $(n_-, n_0, n_+)$** via exact rational Bunch–Kaufman / Sylvester checks proving strict local optimality ($n_- = 0$) vs saddle/ridge degeneracy ($n_- \ge 1$ or rank drop),
   - **Exact-$\mathbb{Q}$ multi-minimum separation & identifiability-ridge obstruction:** exhibit a concrete 2-dispersion bioimpedance sweep with multiple isolated stationary points (proving pairwise box disjointness and strict objective ordering $L(\theta_1^*) < L(\theta_2^*)$ with zero float trust!), PLUS an explicit planted **identifiability-ridge negative control** (coalescing time constants $\tau_1 = \tau_2$) where the Hessian loses rank and Krawczyk contraction cleanly fails!

### Pillar 2 — High-Breakdown Robust C11 Multi-Start Bioimpedance Refitter (`10%–25%` Electrode/Hook Spike Stress Suite)
1. Build a zero-dependency **strict C11 multi-start robust Cole + parasitic-hook refitter** (`-O3 -std=c11 -Wall -Wextra -Werror`, plus `-O1 -g -fsanitize=address,undefined` clean!) combining multi-start initialization, IRLS Huber/Tukey/trimmed high-breakdown robust residuals, and closed-form linear sub-problem projection (`R_0, R_inf` exact weighted projection given `tau, alpha, T_d`) — benchmarked for throughput (`spectra/s` across synthetic cohorts of size `13,276`, matching full NHANES 1999–2004 scale!).
2. Run a rigorous **adversarial benchmark** comparing standard float OLS/LM (modeling CDC-style least squares) vs the robust multi-start C11 engine under:
   - Clean 50-frequency Xitron spectra (verifying zero accuracy penalty on clean data),
   - `10%` and `25%` electrode-contact / high-frequency reactance spike corruption & strong $T_d$ hook artifacts,
   - **Matched null controls & Holm–Bonferroni multiple-testing calibration** (`m / (B + 1)` permutation calibration across spectral features vs single-frequency `50 kHz` phase angle, guarding against false discoveries on scrambled/null labels!).

### Pillar 3 — Exact-$\mathbb{Q}$ Continuous-Box Passivity & Kramers–Kronig Consistency Certifier
Physical tissue bioimpedance $Z(j\omega)$ (after parasitic cable delay removal) must be **positive-real / passive** ($\operatorname{Re} Z(j\omega) > 0$, $-\operatorname{Im} Z(j\omega) \ge 0$, and causal Kramers–Kronig consistent) across the **entire continuous frequency band** $\omega \in [2\pi \cdot 5\,\mathrm{kHz}, 2\pi \cdot 1\,\mathrm{MHz}]$, not merely at 50 discrete sampled frequencies.
1. Build an **exact-$\mathbb{Q}$ continuous-box passivity certifier** (rational interval arithmetic over continuous frequency sub-intervals $[\omega_{\mathrm{lo}}, \omega_{\mathrm{hi}}]$ + exact Sturm/Hermite sign checks on rational impedance numerator/denominator polynomials) proving global passivity over ALL $\omega \in [5\,\mathrm{kHz}, 1\,\mathrm{MHz}]$ (and $[0, \infty)$ for rational multi-Debye circuits!).
2. Construct **planted discrete-frequency passivity misses**: concrete rational / polynomial bioimpedance surrogate fits that pass ALL positivity & residual checks at every one of the **50 discrete Xitron frequencies**, yet violate passivity ($\operatorname{Re} Z(j\omega^*) < 0$ or inductive reactance sign flip!) at an intermediate unmeasured frequency $\omega^*$ caught rigorously by the continuous-box certifier!

## Strict Verification, Resource & Hygiene Rules
- `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, peak RSS `< 750 MiB`, wall time `< 20 min`.
- Run new tests under ALL THREE Python R4 modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (zero bare `assert`s in production/verifier code!).
- Compile and run C11 code with both `-O3 -std=c11 -Wall -Wextra -Werror` and `-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer` (`0` warnings, `0` ASan/UBSan issues).
- Run existing repo tests (`pytest` / `tests/`) to guarantee `0` regressions.
- Follow the repo's exact evidence labelling discipline (`MODEL` / `CHECKER` / `VERIFIED` / `PROVEN`, explicitly distinguishing synthetic Xitron stress suites from real NHANES data!).
- Read and apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to the study `README.md` and GitHub PR title/body: **ZERO internal tracking IDs** (no `B32`, `B35`, `B36`, `B42`, `SOP-*`, `LPI-*`, `K-12`), **ZERO host paths**, **ZERO secrets**.
- Push branch `feat/krawczyk-robust-cole-passivity`, open **1 clean PR** on `Foundation-0/nhanes-bioimpedance`, verify CI checks (`0` failures), and write a crisp receipt (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B42_NHANES_BIOIMPEDANCE_DEC12.md`.
