# MATH0 U14 PR RECEIPT

Date: 2026-12-29. Workspace: `cloud_u14_quantum_tcount`.

## PR

- PR: https://github.com/Foundation-0/math0/pull/479 (OPEN, base `main`)
- Title: "Add verified 90-T qcla_adder_10 and 67-T qcla_com_7 Clifford+T circuits"
- Branch: `feat/quantum-tcount-qcla-adder-exact`, commit `ec9ac9ba` (pushed)
- Path: `studies/quantum-tcount-qcla-adder-exact/` (9 files)
- Staging dir `$HOME/.cache/pr_stage/math0-u14` deleted after push.

## Staged files (all locally verified before staging)

README.md, SHA256SUMS, certificates.md, expected_output.txt, mod5_4.qasm,
qcla_adder_10.qasm, qcla_com_7.qasm, tcount_search.c, verify_tcount.py.

Excluded per instructions: `*.log`, `.lake/`, `lake-manifest.json`,
`PINGPONG_CRITIQUE_U14.md`, `__pycache__`, `CLOUD_U14_REPORT.md`. None were
present in the staged directory (verified with `find`, count 0).

Renames for external hygiene (internal IDs must not leak): the report's
`verify_cloud_u14.py` and `cloud_u14.c` were staged as `verify_tcount.py` and
`tcount_search.c`. File contents are byte-identical to the locally verified
extractions (SHA-256 `c828bb2d...` and `92b40973...`, matching the report
manifest exactly); only the names changed. `certificates.md` was rewritten to
drop the internal report filename from its provenance line.

## Part 1 evidence (local, independent)

- Extraction: verifier, C99 engine, three QASM files, parity-vector/tensor
  certificates extracted verbatim into the workspace. Source SHA-256 values
  match the report manifest exactly, including the single-physical-line `step`
  spelling the report says reproduces the executed verifier hash.
- 3x R4 verification on this machine (Python 3.14.8; report used 3.12.14):
  `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, all with
  `PYTHONDONTWRITEBYTECODE=1`. All RC=0, empty stderr, byte-identical stdout,
  stdout SHA-256 `a88c8e85faf098dd49788fcb5303cd1a913a6bdc7dfdcbd0e10d39d400359f05`
  (matches report Runs 1-3). Columns reproduced: `36 90 238 25 8522`,
  `24 67 203 27 4155`, `5 7 16 3 14`; `5/5 corruptions rejected | 32x32 OK | PASS`.
- C99 engine: compiled warning-free (gcc 16.2.1, `-std=c99 -O3 -Wall -Wextra`),
  telemetry matches report section 5.2 verbatim (deterministic, seed 14).
- QASM extraction: all three `.qasm` SHA-256 values match the report manifest.
- Lean 4.37.1: NOT APPLICABLE. The report contains no Lean source; its claim
  ledger states "Lean formalization | Not produced". No `lake build` /
  `leanchecker` run was possible or claimed. Recorded as N/A, not as a pass.
- `PINGPONG_CRITIQUE_U14.md` written: prior-art table (131 same-width GTO,
  109 FastTODD expanded, 107 LNS expanded, 135 AlphaTensor split vs certified
  90 at original width), verifier scope and limits, and upstream candidacy
  (meamy/feynman holds reference circuits; VivienVandaele/quantum-circuit-optimization
  tracks T-count records and is the cleaner future venue). No third-party PR opened.

## Part 2 evidence

- Re-verification on exact staged bytes (after rename): 3/3 modes RC=0,
  byte-identical stdout, hash `a88c8e85...`; C engine compiles and runs clean.
  No Lean artifacts existed to re-verify; no `.lake/` or `lake-manifest.json`
  present to delete.
- apros gate (`verify_apros_gate.py --dupes --strict`): README.md, certificates.md,
  expected_output.txt, PR body: 0 failures, 0 warnings locally.
- Live PR verification: body fetched back via `gh pr view`, gate on live body
  0 failures / 0 warnings; live README fetched via API from the branch,
  byte-identical to staged, gate 0/0. PR state OPEN, 9 files as staged.
- Zero em dashes, zero @-mentions, zero internal IDs, zero host paths,
  zero model/vendor/CLI names in README.md and PR title/body (gate-enforced
  plus manual sweep). PR body ends with the automated-posting disclosure line.

## Residual risks (unchanged from critique)

- Priority over unpublished/very recent work unestablished; cross-paper
  T-count comparisons hold only within a stated ancilla model.
- Widths 36 and 24 verified by exact symbolic composition, not brute-force
  matrices (matrix comparison runs only for mod5_4, width 5).
- Rank-23 lower bound: contraction histogram machine-checked; MacWilliams
  step is prose, not mechanized; no Lean formalization exists.
