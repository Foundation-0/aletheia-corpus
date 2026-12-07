# Upstream Contribution Candidates (`SOP-23`) — `blaiszik/mintmatter` & `blaiszik/mintchip`

> **STATUS: STAGED ON DISK ONLY — DO NOT OPEN ISSUES OR PRs WITHOUT EXPLICIT USER APPROVAL.**
> All target repositories verified `private == false`, `MIT` license (`2026-12-01`).
> Every finding below has been empirically reproduced against the exact upstream commits (`mintmatter @ d9f04fe1`, `mintchip @ 0cc380b6`).

---

## Candidate 1 (`blaiszik/mintmatter`): Register `matter_msd_subdiffusive` in `rules/` (`44` vs `45` rules & `Tiers = ?` in `matter_bench/REPORT.md`)

- **Target:** `blaiszik/mintmatter` (`MIT`, `main @ d9f04fe1`)
- **Affected Files:**
  - `src/mintmatter/dynamics.py:934-938` (inline issue emission on `panel.issues`)
  - `src/mintmatter/rules/__init__.py:50` (`_FAMILIES` / `rule_table()` returns `44` rules)
  - `gemini-extension.json:4` (advertises `"a 45-rule domain audit"`)
  - `evals/matter_bench/run_bench.py:249` & `evals/matter_bench/REPORT.md:42` (`| matter_msd_subdiffusive | ? | 1 | 1 | 100% | 0 |`)
- **Problem:** `matter_msd_subdiffusive` is emitted directly during `msd()` panel construction (`dynamics.py:934-938`) rather than registered via `@rule(...)` in `src/mintmatter/rules/`. Consequently:
  1. `rule_table()` contains **44** rules instead of the advertised **45**.
  2. `evals/matter_bench/REPORT.md:42` renders `Tiers` as `?` because `matter_msd_subdiffusive` is absent from `rule_table()`.
  3. `check_matter()`'s `checked` rule-by-rule ledger omits `matter_msd_subdiffusive`.
- **Minimal Fix:** Register `matter_msd_subdiffusive` with `@rule("matter_msd_subdiffusive", tier="data", family="thermo", severity="warning", blocks_ship=False, ...)` (or in a `rules/dynamics.py` module imported by `rules/__init__.py`) reading the fitted log–log slope `alpha` from `v.data["fits"]`, and deduplicate with `known` (or remove the duplicate inline emission). Re-run `evals/matter_bench/run_bench.py` to replace `?` with `data`.

---

## Candidate 2 (`blaiszik/mintmatter`): `io/cif.py` `cell_matrix()` & `read_cif()` silent `NaN` / zero-volume `gamma=360` bypass

- **Target:** `blaiszik/mintmatter` (`MIT`, `main @ d9f04fe1`)
- **Affected Files:**
  - `src/mintmatter/io/cif.py:202-214` (`cell_matrix`)
  - `src/mintmatter/io/cif.py:370-381` (`read_cif` cell parameter validation)
- **Empirical Reproducer (verified with NumPy):**
  ```python
  import numpy as np
  from mintmatter.io.cif import cell_matrix

  # 1) gamma=0 -> sin(0)=0.0 -> NumPy 0.0/0.0 = nan -> (nan <= 0) is False!
  m0 = cell_matrix(5, 5, 5, 90, 90, 0)
  # Actual: returns [[5, 0, 0], [5, 0, 0], [0, nan, nan]] with RuntimeWarning (no ExplainError!)

  # 2) gamma=360 passes read_cif's `val <= 0` check and returns a zero-volume cell (det == 0)!
  m360 = cell_matrix(5, 5, 5, 90, 90, 360)
  # Actual: returns finite matrix with det(m360) == 0.0 (no ExplainError!)

  # 3) gamma=nan silently returns NaN matrix; negative lengths a=-5 silently return det=-125.
  ```
- **Root Cause:**
  1. `if cz2 <= 0:` evaluates to `False` when `cz2` is `np.nan` (from `0.0 / 0.0` at `gamma = 0` or `NaN` inputs).
  2. `read_cif()` only checks `if val is None or val <= 0:` (`cif.py:376`) without bounding angles to `(0, 180)`.
- **Minimal Fix:**
  - In `cell_matrix()`: verify `a > 0, b > 0, c > 0`, all 6 inputs `np.isfinite`, `0 < alpha < 180`, `0 < beta < 180`, `0 < gamma < 180`, `abs(sg) > 1e-12`, and `if not (np.isfinite(cz2) and cz2 > 1e-12): fail(...)`.
  - In `read_cif()`: for angle keys, also fail when `val >= 180` (or `not math.isfinite(val)`).

---

## Candidate 3 (`blaiszik/mintmatter`): `rules/crosspanel.py` `reduced()` `ZeroDivisionError` & parenthesized formula drop (`Ca(OH)2`, `Al2(SO4)3`) + `bragg_d` zero-angle guard

- **Target:** `blaiszik/mintmatter` (`MIT`, `main @ d9f04fe1`)
- **Affected Files:**
  - `src/mintmatter/rules/crosspanel.py:32-43` (`reduced`)
  - `src/mintmatter/rules/diffraction.py:99-100` (`bragg_d`)
- **Empirical Reproducer:**
  ```python
  from mintmatter.rules.crosspanel import reduced

  # 1) Unhandled ZeroDivisionError when integer counts are all zero (g = 0 -> c / g)
  reduced("Fe0O0")  # Raises ZeroDivisionError: division by zero (violates CONTRACTS.md Rule 3)

  # 2) Common parenthesized formulas with group multipliers silently return None,
  #    disabling cross-panel Bragg/d-spacing/EXAFS checks for that phase:
  assert reduced("Ca(OH)2") is None       # Expected: "Ca1H2O2"
  assert reduced("Al2(SO4)3") is None     # Expected: "Al2O12S3"
  ```
- **Additional Guard (`rules/diffraction.py:99-100`):** `bragg_d(0.0, 1.5406)` divides by `math.sin(0.0)` and raises `ZeroDivisionError` if a peak list contains `2θ = 0` (or `360`); guard `0 < tt < 360` and return `None` (handling `None` in `xrd_index_inconsistent`).
- **Minimal Fix for `reduced()`:** Expand nested `(group)mult` subgroups cleanly before tokenizing elements, reject formulas with non-positive total counts, and guard `if g > 0:` before dividing by `g`.

---

## Candidate 4 (`blaiszik/mintchip`): `diff.py` small-sample `z = 1.96` false regressions & one-sided zero-variance CI fabrication

- **Target:** `blaiszik/mintchip` (`MIT`, `main @ 0cc380b6`, PyPI `0.2.4`)
- **Affected File:** `src/mintchip/diff.py:357-386` (`_entry_se_or_half`, `_diff_ci`)
- **Empirical Reproducer (verified directly against `mintchip 0.2.4`):**
  ```python
  from mintchip.diff import BenchEntry, diff_benchmarks

  # 1) n=2 samples per side: diff = +3.0, SE_diff = sqrt(1^2/2 + 1^2/2) = sqrt(2) = 1.414,
  #    Welch t = 2.121, df = 2, two-sided p = 0.168 (NOT significant at alpha=0.05).
  #    True Welch 95% CI: 3.0 ± 4.3027 * 1.414 = (-3.08, +9.08) -> straddles 0 (within noise).
  b1 = [BenchEntry("op", value=10.0, samples=(9.0, 11.0), n=2, unit="ms", higher_is_better=False)]
  h1 = [BenchEntry("op", value=13.0, samples=(12.0, 14.0), n=2, unit="ms", higher_is_better=False)]
  r1 = diff_benchmarks(b1, h1, fail_on_regression=5.0)
  # Actual: r1.rows[0].ci = (0.2281, 5.7719), r1.failed = True (false-positive regression!)

  # 2) One-sided missing uncertainty: head has NO samples/stddev/CI, yet _diff_ci sets half_h=0.0!
  b2 = [BenchEntry("op", value=10.0, samples=(9.5, 10.5), n=2, unit="ms", higher_is_better=False)]
  h2 = [BenchEntry("op", value=11.5, unit="ms", higher_is_better=False)]
  r2 = diff_benchmarks(b2, h2, fail_on_regression=5.0)
  # Actual: r2.rows[0].ci = (0.52, 2.48), r2.failed = True (fabricates zero variance for head!)
  ```
- **Minimal Zero-Dependency Fix:**
  1. Add a 30-entry stdlib lookup table for two-sided Student-$t$ critical values $t_{0.975, \nu}$ ($\nu = 1..30$, using $1.96$ for $\nu > 30$) and compute Welch–Satterthwaite degrees of freedom in `_diff_ci()` when both sides have sample sizes `n >= 2` (and use $t_{0.975, n-1}$ in single-entry CIs).
  2. When either `base` or `head` lacks uncertainty (`half_b is None or half_h is None`), return `None` from `_diff_ci()` instead of substituting `0.0` variance for the unmeasured side (preserving honest "no CI available" reporting rather than falsely asserting statistical significance).
