## Summary
Extends the `m3` Lean motif scanner (`feat/m3-motif-scanner`, PR `#28`) so it can scan Mathlib and multi-dependency Lake projects without overwriting `LEAN_PATH` or scanning excluded paths.

### Changes (`+115 / -7`, 2 files)
- Preserves and composes inherited `LEAN_PATH` and Lake dependency paths rather than clobbering `LEAN_PATH`.
- Adds `--use-lake-env`, `--exclude-paths` (supporting exact files and directory prefixes), and `--timeout`.
- Adds a Lake/dependency/exclusion integration test fixture.

## Verification
- Full PR `#28` test suite on Lean `4.36.0`: **PASS** across all three R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
- New Lake/dependency/exclusion integration fixture: **PASS** across all 3 R4 modes on Lean `4.34.1`, `4.35.0`, and `4.36.0` (9/9 runs).
- Live Mathlib read-only smoke test against `1337isnot1337/bsd-further` (`70a78b29`, Lean `4.34.1` + Mathlib): scanned `RankCircuits/Cash/Lemmas.lean` (`K: 20024 -> 19072`, 1 motif / 6 instances, DI-1 admitted) and `HeckeWeil/AR/WBT.lean` (`K: 49518 -> 49171`, 2 motifs, DI-1 admitted) without modifying the target `.lake/` cache.

### Known Follow-Up
- Files with zero eligible theorems (e.g. `RankCircuits/Cash/Parse.lean`) currently raise `K_after must be positive`; tracked for a follow-up guard PR.
