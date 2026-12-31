# Ship Receipt: Grothendieck Bridge & Exceptional Jordan Geometry Study

## PR

- **URL:** https://github.com/Foundation-0/math0/pull/533
- **Number:** 533
- **Branch:** `feat/grothendieck-bridge-exceptional-jordan`
- **Base:** `main`
- **Head SHA:** `231e13ac0521082fac9824515b7f08e0b3a83935`
- **Title:** Add grothendieck-bridge-exceptional-jordan study: exact-arithmetic certificates for lattice, positivity and Albert cubic comparisons

## CI Checks

| Check | Status | Duration |
|---|---|---|
| Analyze (actions) | pass | 39s |
| Analyze (python) | pass | 3m51s |
| CodeQL | pass | 2s |

All checks green.

## Immutable Certificate

- **File:** `grothendieck_bridge_certificates.json`
- **SHA-256:** `e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909`
- **Status:** Byte-identical before and after all edits. Not modified.

## Source Directory SHAs

Directory: `astra84_grothendieck_paradigm/`

| File | SHA-256 |
|---|---|
| MANUSCRIPT.md | `c89affa32f870d1c0bb55e729c19f0e904fbe992a0c0afa80233b022c6d0ec94` |
| STUDY_REPORT.md | `22bfc94e58def23d3f936a51ffc1a8e0a5a5169c5a736f7d0c4681b85c73a430` |
| R4_RECEIPT.json | `03ef1764d12f7be443f600b5d8d48966f768f153afc6ea068c2651904256c0bf` |
| SHA256SUMS.txt | `ee1d5ec5c8a07b75cb295ff938d628644a12617f5d7828aa721b8d5f1b8f14d2` |
| grothendieck_bridge_certificates.json | `e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909` |
| independent_checks.py | `3d4e33634cec8943b0e8c1d561093032a143a03e0ef2da6aaff2966fe3b39d14` |
| mutate_grothendieck_bridge.py | `90ae1cb7b72f9ee7222a33a1d1460cc1f2df0f3192f924afec22f980b8b23da3` |
| run_r4.py | `9605ce8e96df451bb691d2d2249cf2a91a7d8593f40967a3c10e3baa951aeadf` |
| verify_grothendieck_bridge.py | `739789018fbed5c0260772ccae4f52a24b65dfc30427f24d1855ff69274db46a` |

## PR-Tree SHAs (staged)

All 9 canonical files match source directory SHAs exactly. Additional file:

| File | SHA-256 |
|---|---|
| README.md | `179bb45839fa6c1139aaef517da451f074d265c8f7765473bb00fdf61876efcc` |

## Source Dir R4 Replay

```
PASS four=33 albert=23 cone=12 local=23 integral=35 motives=15 text=2 total=143 independent=PASS
mutants=212 killed=212 survivors=0 misattributions=0 exception_only=0
modes=3 usage=7 AST=PASS clean_room=PASS PYCACHE=0
R4 WRITE PASS files=8
R4 CHECK PASS files=8
```

- 143/143 checks
- 212/212 mutants killed
- 8/8 SHA OK
- PYCACHE=0

## Fresh Shallow Clone R4 Output

Clone: `git clone --depth 1 --branch feat/grothendieck-bridge-exceptional-jordan`

```
PASS four=33 albert=23 cone=12 local=23 integral=35 motives=15 text=2 total=143 independent=PASS
mutants=212 killed=212 survivors=0 misattributions=0 exception_only=0
modes=3 usage=7 AST=PASS clean_room=PASS PYCACHE=0
R4 CHECK PASS files=8
```

- 143/143 checks
- 212/212 mutants killed
- 8/8 SHA OK
- PYCACHE=0
- Certificate SHA-256: `e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909` (byte-identical)

## Apros Gate Results

### Staged (local files)

| File | Failures | Warnings |
|---|---|---|
| README.md | 0 | 1 (A8 paragraph length) |
| STUDY_REPORT.md | 0 | 5 (A8 paragraph length) |
| MANUSCRIPT.md | 0 | 47 (A8 paragraph length) |
| PR body | 0 | 0 |

### Live PR body (fetched via GraphQL)

| File | Failures | Warnings |
|---|---|---|
| PR #533 body | 0 | 0 |

All gates pass with `--dupes --strict`: 0/0 hard failures.

## Leak Scan

Strict scan across all 10 files in `studies/grothendieck-bridge-exceptional-jordan/`:

- Zero internal IDs (ASTRA-*, OPUS-*, LPI-*, SOP-*, EXP-*, AUDIT-*, P1-*, P2-*, CS-*, K-*)
- Zero model/vendor/CLI/harness names (outside the standard reproduce command allowlisted by run_r4.py)
- Zero `/home/<user>` paths
- Zero account names (except required PR body attribution line)
- Zero em/en dashes (U+2013, U+2014)
- Zero `@`-mentions in prose

The only grep hits were false positives: the reproduce command (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`) which is the standard pattern across all studies in the repo and explicitly allowlisted by run_r4.py's own scan function, and the regex pattern definition inside run_r4.py itself.

## Changes Applied

### P2-A (prose coverage wording)

`STUDY_REPORT.md`: "compares numerical claims and selected logical clauses" -> "compares selected numerical claims and selected logical clauses"

### P2-B (issue #523 provenance and URL)

`STUDY_REPORT.md` and `MANUSCRIPT.md`: Changed from claiming #523 "posed"/"originates" the inverse-Lefschetz question to accurately stating that #531 formulates the question as a follow-up to issue #523. Changed `/pull/523` to `/issues/523`.

### Apros compliance fixes (MANUSCRIPT.md)

- Fixed A4 action-frame: "Here is a proof avoiding an assumption of generic separation." rephrased
- Fixed A7 duplicate references: removed all inline GitHub #NNN references and URLs from body text, replaced sources section with generic descriptions (matching the pattern used by existing merged studies like j3o-f4-reduction-g8-vector)
- Updated TEXT dict in verify_grothendieck_bridge.py with new document SHA-256 hashes

### Verification after all edits

Full R4 replay re-run after all prose edits: `run_r4.py --write --jobs 2 && run_r4.py --check --jobs 2 && sha256sum -c SHA256SUMS.txt`. All 143 checks pass, all 212 mutants killed, certificate remains byte-identical.

## Staging Cleanup

```
STAGING_ASTRA84B_DELETED_OK
```

Staging directory `$HOME/.cache/pr_stage/grothendieck_bridge_math0_ship/` deleted and confirmed absent.
