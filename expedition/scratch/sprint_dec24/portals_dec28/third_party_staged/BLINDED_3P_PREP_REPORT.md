# Blinded 3P Prep Report — LPI-416

Date: 2026-12-28. Read-only verification. Nothing posted or pushed.

## Candidate 1 — FMM patches (2 repos)

### 1a. sparse_reader.patch → heht24-cyber/fmm-oblique-records
- Live HEAD: `8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd`
- `git apply --check`: clean (exit 0)
- Upstream PRs: 0. Upstream issues: 0. Bug not fixed upstream.
- Before patch: 7/7 malformed input classes silently accepted (bool col, float col, neg col, dup col, parse_frac(1.0), parse_frac(True), float format).
- After patch: 7/7 raise ValueError; valid input still parses.
- Bundled test `test_load_scheme.py`: 3/3 pass under `-I -B`, `-I -O -B`, `-I -B -W error`.
- Leak scan: 0 hits. apros gate: 0/0.
- VERDICT: READY

### 1b. rational_parity.patch → dronperminov/fastmatrixmultiplication
- Live HEAD: `acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c`
- `git apply --check`: clean (exit 0)
- Upstream PRs: 18 total, none address mod-2/fraction reduction. Issues: none relevant.
- Before patch: Fraction(-1,3) in z2 gives Fraction(1,3) not 1; Fraction(1,2) silently truncated to 0.
- After patch: odd-denominator fractions reduce correctly; even-denominator raises ValueError.
- Bundled test `tests/test_mod_two.py`: 3/3 pass under all 3 Python modes.
- Leak scan: 0 hits. apros gate: 0/0.
- VERDICT: READY

Staged: `fmm_pr1_title.txt`, `fmm_pr1_body.md`, `fmm_pr1.patch`, `fmm_pr2_title.txt`, `fmm_pr2_body.md`, `fmm_pr2.patch`.

## Candidate 2 — Cyphrme/factoring-trust issue

- Live repo: default branch `master`, 0 issues, 1 open PR (tyrauber CI, unreviewed).
- LICENSE file present (Apache-2.0) but GitHub API reports `NOASSERTION`/"Other" (SPDX detection gap confirmed live).
- None of the 5 mathematical findings previously opened by anyone.
- Companion study ALREADY LIVE: Foundation-0/math0 PR #429 (author: ahrazzle, OPEN, created 2026-12-28).
  URL: https://github.com/Foundation-0/math0/pull/429
- Issue body links PR #429 as the public reproducible artifact.
- Leak scan: 0 hits. apros gate: 0/0.
- VERDICT: READY

Staged: `cyphrme_issue_title.txt`, `cyphrme_issue_body.md`.

## Candidate 3 — jschmied/slrn#135 comment

- Live issue #135: OPEN, 0 comments (we have not commented).
- All cited numbers verified against deliverable receipts:
  - Cartridge error < 6e-16 vs random basis >= 83% (README.md)
  - "Two separate units can write the very same vector" (MATHEMATICS.md)
  - L1 > 4/3 counterexample with logits (1,-1) vs (-1,1) (MATHEMATICS.md)
  - O(d) basis cost when r < d; rho = L only in dyadic family (MATHEMATICS.md)
- Leak scan: 0 hits. apros gate: 0/0.
- VERDICT: READY

Staged: `slrn135_comment.md`.

## Cleanup & zero-leak proof

- `/tmp/verify_3p_fmm/` deleted (confirmed: directory does not exist).
- Zero-leak scan across all 9 staged deliverable files: 0 hits for LPI-*, SOP-*, OPUS, V30, Track S*, AUDIT-*, /home/*, /Users/*, em dashes, en dashes.
- All 4 .md files pass `verify_apros_gate.py --dupes --strict` with 0 failures, 0 warnings.