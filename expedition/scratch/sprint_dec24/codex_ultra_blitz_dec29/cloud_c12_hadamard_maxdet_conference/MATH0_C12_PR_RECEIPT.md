# MATH0_C12_PR_RECEIPT.md

Ship receipt for the Cloud C12 study (Butson BH(19,15) nonexistence and
order-65 maximal determinant bound) to `Foundation-0/math0`.
Date: 29 December 2026.

## Pull request

- URL: https://github.com/Foundation-0/math0/pull/480
- Title: `Butson BH(19,15) nonexistence certificate and improved order-65 maximal determinant bound`
- Branch: `feat/butson-bh19-15-nonexistence-maxdet` into `main`
- Head commit: `aaeeda45` (9 files, all under `studies/butson-bh19-15-nonexistence-maxdet/`)
- State at receipt time: OPEN

## Part 1: local independent verification (all executed in the workspace)

Python verifier (`verify_c12.py`, extracted verbatim from the report):

| Run | Flags | Result |
|---|---|---|
| 1 | `-I -B` | RC=0, output byte-identical to recorded certificate |
| 2 | `-I -O -B` | RC=0, byte-identical (no `assert`, so `-O` skips nothing) |
| 3 | `-I -B -W error` | RC=0, byte-identical |

All runs under `PYTHONDONTWRITEBYTECODE=1`; no `__pycache__` created.
Local interpreter Python 3.14.8 (report used 3.12); identical results.

- 500/500 mutation rejections confirmed: 400/400 fifth-root replacements
  on the BH(10,5) control, 100/100 sign flips on the order-65 construction.
- Zero skipped cases: every branch ends in a raising `check(...)`.
- Zero floating point: `int` arithmetic only; radical bracketed with
  `isqrt` at scale 10^50.
- C++20 NTT cross-check compiled and run: `mod 47 words 3850 profiles
  3850 complementary 0`, matching the recorded output exactly.
- BH(10,5) positive-control exponent rows regenerated from `entry(i,j)`:
  exact match with the ten printed rows.

Lean 4.37.1 (commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release):

- Command: `host_resource_guard.py --exec --pool lean --min-mem-gib 10
  --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker
  --fresh C12'` (with `--wait-seconds 600` added for pool admission;
  the lean pool is single-slot and shared with other sessions).
- Result: exit code 0. `lake build` 5 jobs OK; `leanchecker --fresh`
  exit 0 (silent on success).
- `#print axioms`: `rounding`, `noTen`, `noEleven`, `witness` all report
  no axiom dependencies.
- Static audit: single `import Init`; zero `sorry`/`admit`/`axiom`/
  `native_decide`/`unsafe` (the only grep hits are the four
  `#print axioms` commands themselves).

Operational notes: an earlier `leanchecker --version` invocation hangs on
stdin and held 10.8 GiB RSS until killed (it starved the guard's memory
check on the first attempt); a competing session's leanchecker held the
single lean pool slot twice, resolved by waiting rather than killing.

`PINGPONG_CRITIQUE_C12.md` written in the workspace. Key findings:
no prior published resolution of BH(19,15) located (Aalto tables mark it
U; Lampio-Ostergard-Szollosi and Egan-Flannery-OCathain classifications
do not cover np=285); concurrent prior art flagged for the order-65 bound
(leaps-in-bounds PR #975, merged 28 Dec 2026, same two-Gram technique,
exact figure unconfirmed, reconciliation required before any N1 claim);
the Lean module covers only terminal obstructions, not the reduction;
mutation testing targets the validators, not the enumeration. Next
targets nominated: BH(17,12) and BH(15,12) (with a note that the
19 == 1 mod 3 normalization does not transfer), order-65 gap closure,
further n == 1 mod 4 maxdet orders, LP(115) unrestricted existence,
symmetric conference 146.

## Part 2: staged ship

- Clone: `$HOME/.cache/pr_stage/math0-c12` (never /tmp), branch
  `feat/butson-bh19-15-nonexistence-maxdet`.
- Staged only locally verified deliverables under
  `studies/butson-bh19-15-nonexistence-maxdet/`: README.md,
  verify_bh19_15_nonexistence_maxdet.py, ButsonBH19Maxdet.lean,
  lakefile.toml, lean-toolchain, lp115_ntt_check.cpp,
  certificate_tables.md, verification_output.txt, SHA256SUMS.
- Excluded as instructed: `*.log`, `.lake/`, `lake-manifest.json`,
  `PINGPONG_CRITIQUE_C12.md`, `__pycache__`, `CLOUD_C12_REPORT.md`.
  Files renamed to remove internal identifiers from staged names.
- apros gate (`verify_apros_gate.py --dupes --strict`): README.md,
  certificate_tables.md, PR title, PR body all PASS with 0 failures and
  0 warnings. Zero em dashes, zero @-mentions, zero internal IDs, zero
  host paths, zero model/vendor names in the external writing.
- Lean re-verified on the exact staged bytes in the staging directory
  (same guarded command, module `ButsonBH19Maxdet`): exit 0, four axiom
  checks clean. `.lake/` and `lake-manifest.json` deleted afterwards.
- Staged Python re-run from the staging directory: RC=0, output matches
  `verification_output.txt`; staged `.py` and `.lean` byte-identical to
  the locally verified originals (diff-confirmed).
- SHA256SUMS generated over the 8 staged files (excluding itself).
- Live verification: PR title and body fetched back byte-identical to
  the gated local files; live gate re-run on the fetched text: 0
  failures, 0 warnings. Live file bytes fetched via the GitHub API on
  the head branch match SHA256SUMS exactly (README.md, Lean module,
  Python verifier, SHA256SUMS itself spot-checked).
- Staging directory `$HOME/.cache/pr_stage/math0-c12` deleted after the
  PR was verified live.

## Honest status (preserved from the report and critique)

- BH(19,15) nonexistence: computer-assisted certificate, enumeration
  verified in exact integer arithmetic, terminal obstructions
  Lean-checked; the reduction is not formalized in Lean.
- Order-65 upper bound 3827929643007201715298525311575818292460 (units
  of 2^64): strictly below Barba; concurrent prior art not fully
  reconciled.
- Global priority: unconfirmed.
