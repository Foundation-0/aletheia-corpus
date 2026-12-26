VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One clean, CI-green, add-only PR on Foundation-0/plate-eclipses (branch feat/exact-box-robust-ephemeris, under studies/exact-box-robust-ephemeris/) cross-pollinating exact-Q continuous-box period-window certification, exact-Q Krawczyk multi-epoch ephemeris isolation, high-breakdown outlier-resistant eclipse folding, and a strict ASan/UBSan-clean C11 10,000+-permutation Holm-calibrated null engine onto century-baseline Harvard DASCH photographic-plate eclipse recovery (upgrading the repository's 40-null scan to B>=10,000 Holm-calibrated permutation nulls, certifying exact continuous period-compatibility intervals and 2033 eclipse ephemeris bounds on checked-in repo data, and catching discrete period-grid alias misses and 25% plate-defect corruption).
WHY_FRONTIER_ULTRA: Century-baseline historical photographic-plate eclipse detection suffers from razor-thin period aliasing across 36,500-day baselines, emulsion/dust outlier spikes, and severe multiple-testing limits when using only 40 null runs across 31 target stars; combining exact-Q continuous-box period-window certification, zero-float Krawczyk multi-epoch ephemeris and alias separation, high-breakdown robust eclipse scoring, and an ASan/UBSan-clean C11 10,000+-null Holm-calibrated engine requires frontier time-series astrophysics, interval algebra, and strict numerical-verification engineering.
ANTI_ROTE_CONFIRMATION: Strictly add-only companion study after inspecting README.md, src/, results/, and open PRs to avoid any overlap; zero fabricated astronomical plate measurements (operates strictly on checked-in repository data plus explicitly labelled controlled synthetic century-cadence adversarial/null benchmarks); delivers exact-Q continuous period-window exclusion certificates, concrete discrete-grid period-miss witnesses, B>=10,000 Holm-corrected permutation statistics across matched cadence nulls, 25% plate-defect robust-vs-LS stress tests, and 3-mode R4 + ASan/UBSan verification.

# Astra Ultra Build 45 (Orthogonal Astrophysics Cross-Pollination — Exact-$\mathbb{Q}$ Continuous-Box Period Certification, Krawczyk Ephemeris Isolation & `B >= 10,000` C11 Holm-Calibrated Null Engine): `Foundation-0/plate-eclipses`

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/plate-eclipses-krawczyk`
**Git Branch:** `feat/exact-box-robust-ephemeris` (checked out cleanly off `origin/main`)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B45_PLATE_ECLIPSES_DEC12.md`

## Step 0 — Own-Terms-First & Open-PR Excavation (REQUIRED FIRST)
1. Inspect `README.md`, `src/`, `results/`, `.github/workflows/` (if any), and check `gh pr list --repo Foundation-0/plate-eclipses --state open` BEFORE writing code.
2. Keep the entire contribution **strictly add-only** under `studies/exact-box-robust-ephemeris/` (plus a minimal path-filtered workflow ONLY if appropriate; zero edits to existing `README.md`, `src/`, or `results/`). Do **NOT** fabricate Harvard/DASCH plate measurements or hit live remote astronomy APIs — run strictly on checked-in repository data/parameters AND explicitly labelled controlled synthetic century-cadence adversarial & null benchmarks!

## Scientific Objectives (3 Coupled Exact-$\mathbb{Q}$ + Strict C11 Pillars)

### Pillar 1 — Exact-$\mathbb{Q}$ Continuous-Box Period-Window & Alias Certification (Catching Discrete Period-Grid Misses!)
Across a ~100-year photographic baseline (`~36,525` days), uniform discrete period grids step right over razor-thin valid ephemeris windows (and rational harmonic aliases $P/k$ can falsely align sparse non-eclipse plates!).
1. Build a **zero-float exact-$\mathbb{Q}$ continuous-box period-window certifier** (`fractions.Fraction` interval arithmetic) over continuous $(P, t_0, D)$ boxes:
   - Given exact rational eclipse-plate timestamps, non-eclipse upper-limit timestamps, and duration bounds (from checked-in repo records for `ASASSN-21co` / `ASASSN-24fw` or exact benchmark tables extracted cleanly from `results/`), partition continuous period intervals $[P_{\mathrm{lo}}, P_{\mathrm{hi}}]$ into:
     (a) **Algebraically refuted sub-intervals** (every $(P, t_0)$ in the box forces an eclipse onto a certified bright non-eclipse plate OR misses a certified dim plate!), and
     (b) **Certified surviving continuous period islands** (quantifying the exact surviving alias families $P, P/2, P/3, \dots$ and exact next-eclipse prediction enclosure for `ASASSN-21co` in 2033!).
2. Construct **planted discrete-grid period misses**: century-baseline sparse-cadence benchmarks where standard uniform floating-point period grids (`10,000` / `50,000` / `100,000` grid steps) miss the true eclipse period $P^*$ completely, while the exact-$\mathbb{Q}$ continuous-box subdividing certifier + C11 interval screener guarantees zero missed windows and pinpoints $P^*$!

### Pillar 2 — Exact-$\mathbb{Q}$ Krawczyk Multi-Epoch Ephemeris Isolation & Alias Ordering
1. Formulate smooth rational-profile (Lorentzian / rational-trapezoid) multi-epoch eclipse timing & depth normal equations over $\mathbb{Q}$ and run an **independent zero-shared-code exact-$\mathbb{Q}$ Krawczyk interval verifier** certifying:
   - Existence, local uniqueness, and exact Hessian positive-definiteness (strict minimum vs saddle!) of isolated $(P^*, t_0^*, \delta^*, w^*)$ ephemeris solutions,
   - Exact rational objective separation between competing candidate periods (e.g., primary period $P$ vs harmonic alias $P/2$ or secondary beat alias),
   - Explicit planted **sparse-epoch collinearity / phase-degeneracy obstruction** (when only 2 dim epochs exist, infinitely many integer-divisor periods $P_k = \Delta t / k$ satisfy the timing equation, producing exact rank deficiency / discrete degeneracy cleanly flagged by the verifier!).

### Pillar 3 — High-Breakdown C11 `B >= 10,000` Holm-Calibrated Null Engine & `25%` Plate-Defect Stress Suite
The existing repository checked period significance against `40` null runs (minimum permutation $p = 1/41 \approx 0.0244$, which cannot survive Holm–Bonferroni across `31` ASAS-SN targets).
1. Build a zero-dependency **strict C11 high-throughput eclipse period-scan & permutation engine** (`-O3 -std=c11 -Wall -Wextra -Werror`, plus `-O1 -g -fsanitize=address,undefined` clean!) supporting both standard mean/BLS-style dip scoring AND **high-breakdown robust median/Huber/trimmed dip scoring**.
2. Execute **`B >= 10,000` matched cadence-preserving null permutations** (plus `m = 31` Holm–Bonferroni multiple-testing calibration `m / (B + 1)` — reporting exact empirical false-positive rates on null cohorts AND exact Holm-adjusted $p$-values on checked-in target data / injected signals!).
3. Run an **adversarial `10%–25%` photographic plate-defect / dust-dimming corruption benchmark** comparing standard mean/BLS dip scoring vs high-breakdown robust C11 scoring (quantifying period-recovery rate, false-alarm rate, and C11 throughput in trials/s!).

## Strict Verification, Resource & Hygiene Rules
- `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, peak RSS `< 750 MiB`, wall time `< 20 min`.
- Run new tests under ALL THREE Python R4 modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (zero bare `assert`s in production/checker code!).
- Compile and run C11 code with both `-O3 -std=c11 -Wall -Wextra -Werror` and `-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer` (`0` warnings, `0` ASan/UBSan issues).
- Read and apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to the study `README.md` and GitHub PR title/body: **ZERO internal tracking IDs** (no `B32`, `B35`, `B36`, `B41`, `B42`, `B45`, `SOP-*`, `LPI-*`), **ZERO host paths**, **ZERO secrets**.
- Push branch `feat/exact-box-robust-ephemeris`, open **1 clean PR** on `Foundation-0/plate-eclipses`. Check `gh pr checks` ONCE (do NOT loop/poll for >2 minutes if hosted GitHub runners are queued — record queued/pass status cleanly and finish!), and write a crisp receipt (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B45_PLATE_ECLIPSES_DEC12.md`.
