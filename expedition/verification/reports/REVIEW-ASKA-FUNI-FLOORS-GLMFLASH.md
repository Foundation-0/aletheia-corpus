# REVIEW-ASKA-FUNI-FLOORS-GLMFLASH — Independent Cross-Family Code/Test/R4 Review of `aska-physical/funi-floors` (`zai-glm-5-3-flash`)

- **Date:** 2026-11-25T09:13Z
- **Reviewer:** Zhipu **GLM 5.3 Flash** (`zai-glm-5-3-flash` via `vibe 3.1.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `git status` clean)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-funi-floors-physical-fix/` (`HEAD d01fcbc78dbc032e1d900a8afa49f6cda5c684cb`, `5 files, +324/-24`)
- **Verdict:** **`APPROVE`** — Live `23/23` tests passed across `-B`, `-O -B`, and `-B -W error`, `0` bare asserts (`ast.Assert`), `studies/` untouched, exact consistency across `verify.py ↔ results/certificate.json ↔ README.md` (`238.49 kN` CFRP shear with `eps_fe <= 0.004`, ACI 318-19 unbalanced punching `v_u = 2.7295 > 2.4635 MPa = 110.80%` honest fail). Two minor non-blocking prose/test notes.

---

## APPROVE

Strict read-only review of `d01fcbc` vs `origin/main` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-funi-floors-physical-fix` (this checkout is HEAD `d01fcbc...`, on branch `fix/cfrp-shear-dimension-aci440-and-aci318-eccentric-punching`).

### Read-only hygiene — PASS
- `PYTHONDONTWRITEBYTECODE=1` exported; all Python runs used `-B`. `git status --porcelain` empty before and after all test runs.
- Changed files exactly `README.md, results/certificate.json, tests/test_physical_hardening.py, tests/test_verify_O_safety.py, verify.py` = 5 files, +324/−24. `git diff origin/main..HEAD -- studies/` is empty: `studies/` untouched.

### Tests — PASS (23 live, zero bare asserts)
- `-B`: **23 passed** (7.75s); `-O -B`: **23 passed** (1 warning, 9.28s); `-B -W error`: **23 passed** (6.83s), covering `test_physical_hardening.py`, `test_nan_and_zoneb_hardening.py`, `test_verify_O_safety.py`.
- The `-O` warning is pytest's own `PytestConfigWarning` from `_pytest/config/__init__.py:1508`, not repo code — tests are unittest `self.assert*`-based (`tests/test_physical_hardening.py:43`), so `-O` strips nothing.
- Bare asserts: grep of `verify.py` → none; `tests/test_physical_hardening.py:138-141` (`test_zero_bare_asserts`) enforces via `ast.Assert` scan.

### Consistency verify.py ↔ certificate.json ↔ README — EXACT
- **CFRP cap**: `verify.py:185-186` sets `eps_fe_aci440_cap = 0.004` and `eps_fe_eff = strict_finite_min(cap, eps_fe_cfrp)`; `Ad = 65.0 mm²/leg` → `238.49 kN` in `results/certificate.json:108`, matching `README.md:15` verbatim. Cap is live, not decorative: over-strained probe (`eps_fe_cfrp=0.0065`) yields identical capacity (`verify.py:434`, control at `verify.py:491`, test lines 69-70), area halves capacity (test line 76), undersized area fails margin (control, `verify.py:492`).
- **ACI 318-19 eccentric punching**: `gamma_v` formula at `verify.py:298` with symbolic square-column identity `gamma_v == 2/5` at `verify.py:69-72`; pattern `M_u = 612.36 kN·m` at `verify.py:427-430`. Certificate patterned block: `vu_total_MPa = 2.7295`, `phi_vn = 2.4635`, `utilization = 1.108` → `README.md:22-23` matches exactly (`80.11%` PASS concentric, `110.80%` FAIL patterned); tests assert util `0.8011`/`>1.05` and `active_collar_passes=False` (test lines 108, 123-124).
- **Honest must-fail framing**: new controls (shell-kern, v010 pattern-moment, CFRP cap/diagonal sizing) all rejected; `tests/test_verify_O_safety.py:49-50` now derives the control count dynamically instead of the hardcoded `10/10` — a correct fix.

### Minor (non-blocking)
- README line 15's `Ad = 65.0 mm²/leg ... 0.004 cap` phrasing implies Ad derives from the strain cap; Ad is actually the geometric leg area and 65.0 mm² is what satisfies the cap — fine as prose, but tighten if you want zero ambiguity.
- `test_physical_hardening.py:104` asserts literal `gamma_v == 0.4`; fine for the square probe, and the rectangular `> 0.4` case is covered at line 130.

No changes requested.
