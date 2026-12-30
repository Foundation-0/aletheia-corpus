# MATH0 Door 61 PR Receipt

**Date:** 29 December 2026
**PR:** https://github.com/Foundation-0/math0/pull/467
**Commit SHA:** `b59e457fd24593d59e73d7e9b510f04ed51a3d89`
**Branch:** `feat/exact-flag-algebra-sos-turan-ramsey`
**Staged directory:** `$HOME/.cache/pr_stage/math0_flag_algebras_turan` (deleted after PR opened)
**Study directory:** `studies/exact-flag-algebra-sos-turan-ramsey/`

## Verification Results

### R4 3-Flag Parity

All three Python modes ran with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`:

| Mode | Command | Exit |
|---|---|---|
| Plain | `python3 -I -B verify_flag_turan_exact.py` | 0 |
| Optimized | `python3 -I -O -B verify_flag_turan_exact.py` | 0 |
| Strict | `python3 -I -B -W error verify_flag_turan_exact.py` | 0 |

- **Byte-identical stdout:** Yes (all three SHA-256: `2fb4574c9c65bffa2da0f91396a3bfb0c99fa7a07907220a072ddb1dd44be303`)
- **Bare `assert` statements:** 0
- **Mutations rejected:** 34/34
- **Final line:** `PASS certificates=14 Ramsey=10 Turan=164 weighted=1`

### SHA256SUMS

- **Files covered:** 221
- **`sha256sum -c SHA256SUMS`:** 100% OK (zero failures)

### apros Gate (`--dupes --strict`)

| File | Result |
|---|---|
| `README.md` | PASS (0 failures, 8 A8 warnings) |
| `turan.md` | PASS (0 failures, 11 A8 warnings) |
| `ramsey.md` | PASS (0 failures, 6 A8 warnings) |
| PR title | PASS (0 failures) |
| PR body | PASS (0 failures, 4 A8 warnings) |

A8 warnings are paragraph-length advisories only, never failures. One A7 duplicate-URL failure in `turan.md` (Mattheus thesis URL appearing twice) was fixed by removing the second inline link before the final gate run.

### Scrub Grep

```
git grep -iE 'door.?61|LPI-|SOP-|CS-[0-9]|Track S|KG-|/home/|shahid|codex|astra|vibe|mistral|gemini|claude|opus'
```

**Result:** 0 hits (exit 1). Also zero em dashes (U+2014) and zero @-mentions in all staged files.

### Files Staged

222 files committed across:
- `README.md` (renamed from `DOOR61_RAMSEY_TURAN_FLAG_REPORT.md`)
- `verify_flag_turan_exact.py` (renamed from `verify_door61_exact.py`)
- `turan.md`, `ramsey.md`, `R4.txt`, `SHA256SUMS`
- `certificates/` (14 JSON files)
- `witnesses/` (175 JSON files: 10 Ramsey + 164 Turán + 1 weighted K5)
- `prior_art/` (7 files)
- `search/` (22 files: Python, C, shell, logs)

Excluded: `astra_ultra_door61.log`, `STAGING.md`, `vibe_math0_door61_pr.log`, `SHA256SUMS` (regenerated).

### Cleanup

Staging directory `$HOME/.cache/pr_stage/math0_flag_algebras_turan` deleted with `rm -rf` after PR was opened. Confirmed absent.
