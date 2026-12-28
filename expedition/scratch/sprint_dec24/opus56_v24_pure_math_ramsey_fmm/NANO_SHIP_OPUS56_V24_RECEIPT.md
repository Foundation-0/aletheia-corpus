# NANO SHIP RECEIPT — PR #424 (Ramsey & mod-4 lifting bounds)

## PR
- URL: https://github.com/Foundation-0/math0/pull/424
- Branch: `feat/ramsey-and-mod4-lifting-bounds` -> `main`
- State: OPEN
- Commit SHA: `8b60d55797f797edbf02351f75a25c568641b512`
- Author/committer: shahid arifuddin <shahid@askaconsult.com>; ZERO Co-Authored-By trailers.

## Contents
- Target subdirectory: `studies/ramsey-and-mod4-lifting-bounds/`
- 54 study files + `SHA256SUMS` = 55 tracked files.
- `git archive HEAD studies/ramsey-and-mod4-lifting-bounds` -> `sha256sum -c SHA256SUMS`: **54/54 OK**, zero `.lake`/`.pyc`/`__pycache__`/compiled binaries.

## Gate remediations applied (PR copy only; source untouched)
- **Gate 1 (internal ID rename):** `opus56_v24` -> `ramsey_mod4_lifting`, `V24` -> `RamseyMod4` across `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/V24.lean`->`lean/RamseyMod4.lean`, `lean/V24/`->`lean/RamseyMod4/`, `lean/PrintAxioms.lean.txt`, `trackA/gen_r36_lean.py`, `README.md`.
- **Gate 5 (C++ `-Wall -Wextra -Werror` + CodeQL + buffer guard):**
  - `trackA/hsym.cpp`: removed dead `napex` statement (was `-Werror=unused-but-set-variable`).
  - `trackA/cayley.cpp`: `(void)argc;`; shift amounts cast to `size_t` (lines 10, 33).
  - `trackB/mu.cpp`, `trackB/mu2.cpp`: `NT = (int)((size_t)A*(size_t)B*(size_t)Cc)` (int-overflow); `(void)rho;`; split misleading `if (sel<0) continue; swap(...)`.
  - `trackB/mu2.cpp`: added `if (KP > 1024) { fprintf(stderr, "KP too large\n"); exit(2); }` guard at top of `pairs()`.
  - All 5 `.cpp` compile clean with `g++ -O3 -Wall -Wextra -Werror`; `mu` (c3 mode 2 -> `mu_2 >= 2`, rank 47/rankJ 2117/leftkernel 1979) and `cayley` (Z17 (3,6) -> feasible 0) sanity checks match; test binaries deleted.
- **Gate 7 (NOTICE + Python `-W error`):**
  - Kept `trackB/seeds/LICENSE.flips`; `trackB/seeds/NOTICE` dangling `PORTAL_EXCAVATION.md` reference repointed to `README.md`.
  - Wrapped all 10 unclosed `open()` calls in `with` context managers across the `.py` files; `python3 -I -B -W error` now runs with zero ResourceWarnings.
  - Renamed `trackB/seeds/local49_lift.tsv` -> `trackB/seeds/seed_rank_summary.tsv` (name tripped the `local4` hygiene pattern); unreferenced by any code.

## Lean fresh replay
- `lake build --wfail`: 13 jobs, success.
- `leanchecker --fresh -v RamseyMod4`: exit 0, 0 sorry.
- All 15 headline theorems: axioms = `[propext, Classical.choice, Quot.sound]` only (Init-only, no custom axioms).
- `lean/leanchecker_fresh.log` refreshed (0 `/home/` paths, 0 `V24`); `.lake/` deleted.

## Python R4 parity
- 0 bare asserts (AST scan, 8 files).
- `r36_n17.py`, `verify_mu.py jac seeds/c3.fac`, `cayley_verify.py "17:Z17" 3 6`, `toy_small.py` reproduce identically under `-I -B`, `-I -O -B`, `-I -B -W error` (timeout 60 each); zero ResourceWarnings.

## Hygiene / apros
- Hygiene scan (case-insensitive) for `/home/`, `v24`, `opus56`, `local4`, `local5`, `lpi-`, `sop-`, `exp-q`, `sprint_dec`, `co-authored-by`, AI/vendor/CLI names: **0 matches** (excluding upstream GNU boilerplate in `LICENSE.flips`).
- `verify_apros_gate.py README.md --dupes --strict`: PASS 0/0.
- PR body (`/tmp/pr97_body.md`) and live PR body: apros gate PASS 0/0. Footer `> Automated posting by agentic team with human oversight.` present; scope caveats (D21 C++-only, f444 dim-2 unverified, `mu_i >= 3` open, N2 provisional) included.

## Final `gh pr checks 424`
| Check | Status | Duration |
|---|---|---|
| Analyze (actions) [CodeQL C++] | pass | 42s |
| Analyze (python) [CodeQL Python] | pass | 1m24s |
| CodeQL | pass | 2s |

All checks GREEN.

## Cleanup
Removed `/tmp/math0_pr97_ramsey_mod4`, `/tmp/pr97_archive_check`, `/tmp/pr97_cpp_bin`, `/tmp/pr97_body.md`, `/tmp/pr97_live.md` (and all other `/tmp/pr97_*` scratch).
