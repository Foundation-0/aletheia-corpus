# PR Receipt: Subspace & Covering Code Bounds Study

**Date:** 29 December 2026 UTC
**Target repo:** `Foundation-0/quotient-lp-bounds`

## Live PR

- **URL:** https://github.com/Foundation-0/quotient-lp-bounds/pull/41
- **Title:** Subspace and covering code bounds: 4 strict improvements including A_3(10,6;4) ≤ 558,731 and K_2(27,2) ≥ 380,673
- **Branch:** `feat/subspace-covering-exact-bounds` (base `main`)
- **State:** OPEN
- **Commit SHA:** `cfe046037febfaf6938e6ddcf2b0671d4af6e0d0`
- **Files:** 91, all under `studies/subspace-and-covering-bounds/`
- **Live verification:** `gh pr view` title/body fetched back and compared byte-for-byte with the gated local copies (identical modulo GitHub's trailing newline); apros gate re-run on the live fetched text: PASS, 0 failures, 0 warnings.

## Staging

- **Staged directory:** `$HOME/.cache/pr_stage/quotient_lp_subspace_covering` (cloned clean from `Foundation-0/quotient-lp-bounds`, branch `feat/subspace-covering-exact-bounds`)
- **Study slug:** `studies/subspace-and-covering-bounds/`
- **Cleanup:** staging directory deleted with `rm -rf` after the PR was opened and verified live. Confirmed absent.

## Verification results (all run inside the staged repo)

### R4 3-flag parity

`verify_subspace_covering_exact.py` run with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` under all three modes:

| Mode | Exit | Stdout SHA-256 |
|---|---|---|
| `python3 -I -B` | 0 | `2f93b12b826d475ced47261b2415250713ee0b2cd02828a45b0b0b74230b6874` |
| `python3 -I -O -B` | 0 | `2f93b12b826d475ced47261b2415250713ee0b2cd02828a45b0b0b74230b6874` |
| `python3 -I -B -W error` | 0 | `2f93b12b826d475ced47261b2415250713ee0b2cd02828a45b0b0b74230b6874` |

- Byte-identical stdout across all three modes (`cmp` clean).
- 0 bare `assert` statements in the verifier.
- Final line: `PASS 287 benchmark cells, matching results.csv`.
- `bash search/replay.sh` end-to-end: exit 0 (3-mode cmp + `R4.txt` + `R4_modes.sha256` checks all pass).
- `R4.txt` refreshed from the new run; identical to the source `R4.txt` except line 1 (banner scrubbed from the internal project name to "Subspace and covering exact replay"). `R4_modes.sha256` refreshed with the three identical digests above.

### SHA256SUMS

- Regenerated over all 90 staged files (excludes itself, mirroring the source manifest convention).
- `sha256sum -c SHA256SUMS`: **90/90 OK, exit 0**.

### apros gate (`verify_apros_gate.py --dupes --strict`)

Run on every staged prose file plus PR title and PR body:

| File | Result |
|---|---|
| `README.md` | PASS, 0 failures |
| `REPORT.md` | PASS, 0 failures |
| `STAGING.md` | PASS, 0 failures |
| `prior_art/README.md` | PASS, 0 failures |
| `search/subspace_proofs.md` | PASS, 0 failures |
| `search/lower.md` | PASS, 0 failures |
| `search/subspace.md` | PASS, 0 failures |
| `search/covering.md` | PASS, 0 failures |
| PR title | PASS, 0 failures, 0 warnings |
| PR body | PASS, 0 failures, 0 warnings |
| Live fetched PR title + body | PASS, 0 failures, 0 warnings |

(Remaining A8 paragraph-length warnings on the dense mathematical proof files are non-blocking by gate design; the required files all report 0 failures.)

### Scrub grep

`git grep -iE 'door.?60|LPI-|SOP-|CS-[0-9]|Track S|KG-|/home/|shahid|codex|astra|vibe|mistral|gemini|claude|opus'` over the staged study: **0 hits**.

Also confirmed: 0 em dashes (U+2014), 0 spaced en dashes, 0 `@`-mentions in prose, no PDFs, no compiled binaries, no `__pycache__`/`.pyc`, no files over 15 MB, no log files.

## Scrub and exclusion summary

- Renamed: `DOOR60_SUBSPACE_COVERING_REPORT.md` -> `REPORT.md`; `verify_door60_exact.py` -> `verify_subspace_covering_exact.py`; all internal references updated (report, STAGING.md, `search/replay.sh`).
- Internal project name removed from: report title, STAGING.md title, verifier stdout banner, `search/cover.c` and `search/cover_algebra.c` header comments, `search/subspace.md` build path (`/tmp/door60sub` -> `/tmp/subspace_construct`).
- Excluded: `astra_ultra_door60.log`, `vibe_quotient_lp_door60_pr.log`, all 17 third-party PDFs in `prior_art/`, all 6 third-party HTML snapshots, all 4 third-party `ref-*.yml` files (their notes fields name external AI vendors; they are third-party content, so excluded rather than edited).
- PDF/HTML references in markdown replaced with clean public arXiv/publisher URL citations (each URL appears at most once per document; repeat mentions are plain text).
- `prior_art/` staged with only: `README.md` (rewritten source ledger with public URLs), `subspace.csv`, `covering.csv` (verifier-required pinned grids), `bayreuth_requests.txt` (audit evidence for the API-timeout disclosure).
- `search/benchmarks.py` and `search/rebuild.sh` kept with documented conditional handling: the third-party source documents are not staged, so table regeneration runs only when they are downloaded from the cited public URLs.
- Headline results preserved faithfully: A_3(10,6;4) ≤ 558,731 (gain 8), A_4(10,6;4) ≤ 17,110,259 (gain 14), A_5(10,6;4) ≤ 246,503,728 (gain 23), K_2(27,2) ≥ 380,673 (gain +177); 128 Grassmannian cells + 159 covering cells; 66,118,955 unordered projective pairs; Bayreuth API timeout disclosed in REPORT.md, README.md, PR body and `prior_art/README.md`.
