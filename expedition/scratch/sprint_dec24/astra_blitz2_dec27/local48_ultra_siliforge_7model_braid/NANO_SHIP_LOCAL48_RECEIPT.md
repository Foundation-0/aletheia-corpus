# NANO SHIP RECEIPT — SiliForge v1 shipped to weft-loom

- PR: https://github.com/Moissanite-Labs/weft-loom/pull/86 (OPEN, base main)
- Branch: feat/siliforge-v1-braid
- Commit: 62b30ce21df2f338bb9582c6eaa32c5c8f5b923d
- Author: shahid arifuddin <shahid@askaconsult.com>, zero Co-Authored-By trailers
- Commit contents: 49 files (48 under experiments/siliforge_v1_braid/ plus the index row in experiments/README.md)

## Reproduction in the PR copy

`./reproduce.sh` run twice (before and after the CI-driven packed.hpp fix), both EXIT=0:
sha256sum -c at start and end, both native builds under `-Wall -Wextra -Werror`
(-O3 and ASan/UBSan), 25/25 unittest tests, byte-identical regenerated
matrix.csv/trials.csv/matrix.json/manifests/footprints.csv, Lean 4.37.1 fresh
replay with leanchecker (32 theorems, none depends on any axiom), and the apros
gate 0 failures / 0 warnings on all three record Markdown files. Zero build
artifacts left behind (no .o, ELF, .pyc, __pycache__, .lake, .siliforge.*).

## Gate-7 CodeQL fix summary

- `src/cpp/braid.cpp`: `size` is now `std::size_t` with an explicit cast of `n`
  (bound checked 0..2048); `count` handled as `std::streamoff` with explicit
  `std::size_t` comparisons; `memcpy` length and pointer offsets use `size_t`
  arithmetic (the advisory lines 44, 47, 53, 54). Also moved the remaining
  signed `int` index/byte multiplications to `size_t`: `row()`'s `i*64`, the
  `Paths` `2*i` edge index, and the `take()` counts `n*64` / `n*2`.
- `src/cpp/packed.hpp`: the `8*b` and `8*bits` widenings to `size_t` made
  explicit. CI then surfaced one further alert the audit had scoped out
  because it is unsigned, not signed: `Matrix w(rows*cols)` at line 156,
  an unsigned int multiplication converted to `size_type`. Fixed with
  `static_cast<std::size_t>(rows)*cols`. CodeQL now reports 0 new alerts.

## Verification results

- `git archive HEAD experiments/siliforge_v1_braid`: 48 files,
  `sha256sum -c SHA256SUMS` 47/47 OK (100%), zero ELF binaries, zero
  .pyc / .lake / __pycache__ / .o in the archive.
- Hygiene scan of all shipped files: zero `/home/` paths, zero secrets or
  credentials, zero `Co-Authored-By`, zero internal IDs (LOCAL4x/5x, EXP-Q,
  LPI-, SOP-, CS-, Track S, sprint_dec), zero .html. The only vendor-name
  hits are the study's fictional layout names (Dory, Qwen, Gemma, Nemotron,
  Inkling, Glimmer, Mistral-5-Nano) inside the audited result data, which
  byte-identical replay depends on.
- apros gate `--dupes --strict`: 0 failures, 0 warnings on README.md,
  FORGE_RUNBOOK.md, BRAID_INTERFERENCE_REPORT.md, experiments/README.md, and
  the live PR body. experiments/README.md needed five pre-existing duplicate
  links demoted to plain text and one 518-character paragraph split (both
  pre-existing on main) because the file had to be modified for the index row.
- Index CI: `scripts/check_index.py` passes (37 records indexed),
  `test_check_index.py` 7/7.

## Final `gh pr checks 86` (all pass)

| Check | Result |
|---|---|
| Analyze (actions) | pass |
| Analyze (c-cpp) | pass |
| Analyze (javascript-typescript) | pass |
| Analyze (python) | pass |
| CodeQL | pass |
| audit-ledger-tooling | pass |
| indexes | pass |
| siliconcordat-cut-bundle | pass |

## Cleanup

Removed /tmp/weft_loom_pr94_siliforge, /tmp/pr94_archive_check,
/tmp/pr94_body.md, /tmp/pr94_live.md and the reproduce logs.
