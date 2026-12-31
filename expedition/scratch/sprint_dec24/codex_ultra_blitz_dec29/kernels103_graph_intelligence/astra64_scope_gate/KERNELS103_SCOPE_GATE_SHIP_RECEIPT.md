# Ship receipt: kernels 103 scope-polarity short-gate bundle (R2)

Date: 2026-12-30. Branch `feat/kernels103-scope-polarity-short-gate` on
`Moissanite-Labs/kernels`, commit `066b18e`.

## Published artifacts

- PR: https://github.com/Moissanite-Labs/kernels/pull/106 (Refs #103, does not close it)
- Issue comment: https://github.com/Moissanite-Labs/kernels/issues/103#issuecomment-8237405073
  (answers comment #8235303550)
- Study directory: `studies/kernels103-scope-polarity-short-gate/` (28 files, ~17 MB)

## Bundle contents

- `README.md`, `REPORT.md`: apros-clean prose with the SHORT_GATE_INFEASIBLE
  verdict at 16K, all Layer A / B / C tables, minimal counterexamples,
  RTX 3080 board-only energy (6,115 tok/s, 3,266.39 MiB, 79.61 W,
  497.68 J/correct, whole-system unavailable), reproduction commands and
  the probe-versus-transformer mechanistic diagnosis.
- 12 leak-free CSV tables, 6 evaluation tapes plus `NVML.json.gz`.
- `STAGE1_VERDICT.json`, `GPU_TEARDOWN.json` (0 leak hits, shipped as-is)
  and a sanitized `STUDY_SUMMARY.json`.
- `ledger.py` (standalone 32-slot engine), `models_reference.py`
  (LinearProbeHead 13,831 params vs LocalScopeHead 124,618 params, both
  counts confirmed by execution), `verify_study.py`, `mutate_study.py`,
  `SHA256SUMS.txt` over all 27 other files.

## Verification results (staging clone and fresh clone, identical)

- Leak scan (`rg` pattern plus `zgrep` on all `.gz`): 0 hits, both clones.
- `sha256sum -c SHA256SUMS.txt`: RC=0, both clones.
- R4 parity on `verify_study.py` and `mutate_study.py` under `-I -B`,
  `-I -O -B`, `-I -B -W error` with `CUDA_VISIBLE_DEVICES=""`
  `HF_HUB_OFFLINE=1` on the aletheia-gpu interpreter: rc=0, 0 stderr bytes,
  byte-identical stdout in all three modes and across both clones
  (verify sha256 c4f2712787f996cb209eab78f1d8beb9956614c7f9bcf91e6a5fb4bd954c0557,
  mutate sha256 385a07b498d9c0d4f5c11502794df1beb2abdd3111e06d53667b7ca9cb32151d).
- Bare asserts (AST walk): 0. WEIGHTS=0 in both JSON records.
- `verify_study.py`: PASS. It recomputes the 3,024 matched opportunities per
  arm and split, all Layer A / B / C tables, replays all 2,592 paired
  negation rows through `ledger.py` with labels re-derived from tape logits
  and locked cuts (72/72 possessive negations written by arm 3a vs 0/72 by
  the probe), re-derives gates G1 to G5 and the verdict, and re-integrates
  all 216 NVML meters plus the whole-run trace from raw samples.
- `mutate_study.py`: 41/41 semantic negative controls killed, 0 survivors,
  0 crashes.
- apros gate `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings
  on staged `README.md`, `REPORT.md`, PR body and issue comment, and again
  on the LIVE PR body and LIVE issue comment fetched back via `gh`
  (live text identical to the staged drafts except one trailing newline
  added by `gh`). Both live posts end with
  "Posted via an automated research workflow on behalf of ahrazzle."

## Cleanup

Both staging clones (`~/.cache/pr_stage/kernels103_scope_gate` and
`..._verify`) were deleted after verification. Staged drafts and live
fetches remain at `~/.cache/pr_stage/KERNELS103_*.md` and
`~/.cache/pr_stage/LIVE_*.md`.

## Notes

- Internal hash-chained files (PREREGISTRATION.json, LOCK.json,
  TEST_OPEN.json, design64.py, checks64.py, guard64.sh, briefs, logs) were
  not shipped or altered; the bundle is self-contained with zero external
  sibling imports.
- `MUTATIONS.json` and `R4_PARITY.json` from the internal harness were not
  shipped (they reference internal script names); their results are
  recorded as history in `STUDY_SUMMARY.json` and the shipped
  `mutate_study.py` re-tests the public bundle independently.
- The commit message omits the usual agent co-author trailer because the
  brief bans vendor and CLI names in everything published to this repo.
- G6 (causality) is carried as a recorded flag in `STAGE1_VERDICT.json`; it
  is not independently recomputable from the shipped tapes, and
  `REPORT.md` says so.
