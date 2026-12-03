# REVIEW-ASKA-FUNI-FRAME-GLMFLASH — Independent Cross-Family Code/Test/R4 Review of `aska-physical/funi-frame` (`zai-glm-5-3-flash`)

- **Date:** 2026-11-25T09:13Z
- **Reviewer:** Zhipu **GLM 5.3 Flash** (`zai-glm-5-3-flash` via `vibe 3.1.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `git status` clean)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-funi-frame-physical-fix/` (`HEAD b2bc674a9fe64372a9b70409b09af2c82cbaa70c`, `4 files, +461/-55`)
- **Verdict:** **`APPROVE`** — Live `7 passed + 4 subtests` across `-B`, `-O -B`, and `-B -W error`, plus `python -O verify.py` (`16/16 controls PASS`), `0` bare asserts (`ast.Assert`), exact `verify.py ↔ results/certificate.json ↔ README.md` consistency (`34.96`/`152.15`/`128.18 mm`, `2.08 min` wall mPCM, `11.65 min`/`1,942.17 kWh` NTU skid, `COP_ads` `0.2174` @ 40°C / `0.1279` fail @ 45°C / `42.04°C` ceiling).

---

## Verdict: **APPROVE**

### Evidence (all commands run read-only; `git status --porcelain` clean before and after)

**1. Test execution — all three modes pass**

| Mode | Result |
|---|---|
| `python -B -m pytest` (both files) | **7 passed + 4 subtests** |
| `python -O -B -m pytest` | **7 passed + 4 subtests** |
| `python -B -W error -m pytest` | **7 passed + 4 subtests** (zero warnings escalated) |
| `python -O verify.py` (module entry) | `[PASS] funi-frame v0.1.2 — 16/16 controls` |

**2. `-O` hardening — no `assert`-stripping hazard.** AST scan of `verify.py` finds **zero `ast.Assert` nodes**; all checks are raised `ValueError`s or explicit comparisons, so `-O` cannot silently disable verification. The suite confirms this by passing identically under `-O`.

**3. Cross-artifact consistency — exact match across `verify.py` ↔ `results/certificate.json` ↔ `README.md`:**

- Arch deflection: `delta_vault` **34.96 mm**, unprestressed **152.15 mm**, incremental-live **128.18 mm** — present and consistent in all three.
- Wall mPCM: passive ride-through **2.08 min** (convection-limited), ideal-bucket **28.3 min** — consistent.
- Sorption COP: `cop_ads_at_40C` **0.2174**, 45 °C failure **0.1279** (`Q_drive` 11.725 MW > 8.5 MW, `alpha*` 88.66% > 85%), self-cooling ceiling **42.04 °C** — `certificate.json` values match the README narrative exactly, and the live `solve_three_tier_tes_and_cooling()` recomputation reproduces them.
- NTU derating: `eps(1.5) = 0.7769` → **11.65 min / 1,942.17 kWh** usable, 107.27 m³ for full 15 min — README:25 matches certificate.

**4. Code quality of the diff.** `_cop_ads_state()` correctly clamps via `max(0, …)` and validates `eta_II ≤ 1`; the `T_rec > T_chw` and `td > tc` guards in `_cop_rev()` close the division-by-zero / negative-ΔT corners; the `cop_ads ≤ 0` raise prevents silent nonsense divergence. The `cop_ads_ref` vs. state-dependent `cop_ads` split correctly pins the reversible-limit algebra (`T_rec_max` uses `cop_ads_ref`, matching the fixed-anchor `eta_II` construction).

**Minor note (non-blocking):** the `-O` pytest run emits 1 benign warning (pytest internals, not project code); no action needed.

No files were created, modified, or deleted; working tree is clean.
