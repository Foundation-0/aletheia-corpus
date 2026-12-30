# Continuum Bounce-4 Ship Receipt

Date: 2026-12-30

## PR #106 Push

- **PR URL:** https://github.com/Foundation-0/continuum/pull/106
- **Branch:** `feat/equilibrium-resolution-obstructions`
- **Pushed HEAD SHA:** `9a87dc4e1a1536a53c427d0c232de1bb2b09fc16`
- **Previous HEAD SHA:** `277882825fcd1e134c853247ef7ad8d30717d4ad`
- **Files committed:** 101
- **Total payload size:** 1.1 MiB (under 2 MiB limit)
- **Directory:** `studies/equilibrium-resolution-obstructions/kerr_newman_fourth_bounce_replication/`

## Live Comment URLs

| PR | Comment URL |
|---|---|
| #106 | https://github.com/Foundation-0/continuum/pull/106#issuecomment-8229682019 |
| #102 | https://github.com/Foundation-0/continuum/pull/102#issuecomment-8229683089 |
| #101 | https://github.com/Foundation-0/continuum/pull/101#issuecomment-8229684206 |

## Fresh-Clone Verification (at `9a87dc4`)

Fresh shallow clone of `Foundation-0/continuum` at branch `feat/equilibrium-resolution-obstructions`, HEAD `9a87dc4e1a1536a53c427d0c232de1bb2b09fc16`:

| Check | Result | Exit |
|---|---|---|
| `sha256sum -c SHA256SUMS` | all 100 entries OK | 0 |
| `python3 -I -B verify_bounce4.py` | `PASS exact operators \| 8 grid pairs \| 77 CPU records \| 10 area pairs \| 200 mutations killed \| 0 survivors` | 0 |
| `python3 -I -B mutate_bounce4.py` | `PASS 189 semantic + 11 integrity = 200 killed, 0 survivors` | 0 |
| `python3 -I -B run_r4.py` | `3/3 equal, empty stderr, b7e89386ec9e9608f7ccbca156fd040e73aef75118f4025786a7118286b035ef` | 0 |

R4 parity: byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error` with zero stderr.

## Apros Gate Receipts

### Staged (pre-post)

| File | Command | Result |
|---|---|---|
| `REPORT.md` | `verify_apros_gate.py --dupes --strict` | 0 failures, 0 warnings |
| `README.md` | `verify_apros_gate.py --dupes --strict` | 0 failures, 0 warnings |
| `comment_pr106.md` | `verify_apros_gate.py --dupes --strict` | 0 failures, 0 warnings |
| `comment_pr102.md` | `verify_apros_gate.py --dupes --strict` | 0 failures, 0 warnings |
| `comment_pr101.md` | `verify_apros_gate.py --dupes --strict` | 0 failures, 0 warnings |

### Live (re-fetched via `gh api`)

| Comment | Command | Result |
|---|---|---|
| #106 (8229682019) | `verify_apros_gate.py --dupes --strict` | 0 failures, 0 warnings |
| #102 (8229683089) | `verify_apros_gate.py --dupes --strict` | 0 failures, 0 warnings |
| #101 (8229684206) | `verify_apros_gate.py --dupes --strict` | 0 failures, 0 warnings |

## Leak Scan (0 leaks confirmed)

Scoped to payload directory and all three live comment bodies:

| Category | Payload | #106 live | #102 live | #101 live |
|---|---|---|---|---|
| Em dashes (U+2014) | 0 | 0 | 0 | 0 |
| En dashes (U+2013) | 0 | 0 | 0 | 0 |
| Host paths (`/home/`) | 0 | 0 | 0 | 0 |
| Internal IDs (ASTRA/OPUS/LPI/SOP/CS/EXP-Q) | 0 | 0 | 0 | 0 |
| @-mentions | 0 | 0 | 0 | 0 |
| Model/vendor/CLI names | 0 | 0 | 0 | 0 |
| Bare `assert` in Python | 0 | n/a | n/a | n/a |
| `/tmp/` references | 0 | 0 | 0 | 0 |
| `session_` references | 0 | 0 | 0 | 0 |
| Footer line present | n/a | yes | yes | yes |

## Staging Cleanup

- `$STAGE` (`[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/continuum-bounce4-ship`): deleted, verified absent
- `$STAGE-fresh` (`[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/continuum-bounce4-ship-fresh`): deleted, verified absent

## Files Excluded from Payload

- `astra49_continuum_bounce4.log` (session log)
- `BRIEF_ASTRA49_CONTINUUM_BOUNCE4.md` (internal brief)
- `DRAFT_PR106.md`, `DRAFT_REPLY_PR101.md`, `DRAFT_REPLY_PR102.md` (internal drafts)
- `ASTRA49_CONTINUUM_BOUNCE4_REPORT.md` (renamed to `REPORT.md`)

## Changes Made During Cleaning

1. Renamed `ASTRA49_CONTINUUM_BOUNCE4_REPORT.md` to `REPORT.md`
2. Updated `verify_bounce4.py`: changed `REPORT` constant, removed DRAFT files from `COPY` list, added `README.md` to `COPY`, removed DRAFT-specific prose check
3. Wrote new `README.md` following sibling directory convention
4. Regenerated `SHA256SUMS` (100 entries, sorted, deterministic)
5. Fixed one paragraph-length warning in `README.md` (split 452-char paragraph)
