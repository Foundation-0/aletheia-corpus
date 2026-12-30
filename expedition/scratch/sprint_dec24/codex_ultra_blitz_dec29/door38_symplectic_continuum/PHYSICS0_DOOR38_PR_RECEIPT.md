# PR Receipt: Processed Symplectic Integration & Reversible Coarse-Graining Study

## PR Details

- **URL:** https://github.com/Foundation-0/physics0/pull/26
- **Branch:** `feat/processed-symplectic-reversible-coarse-graining`
- **Commit SHA:** `013f271d3db10b0bbd20ae9d09b95c5ed8d3cfda`
- **Base:** `main`
- **State:** OPEN
- **File count:** 41 files (40 study files + SHA256SUMS)
- **Total size:** 676 KB
- **Path:** `studies/processed-symplectic-reversible-coarse-graining/`

## Verification Receipts

### R4 Checks (3 isolated modes)

| Mode | Command | Result |
|---|---|---|
| isolated | `python -I -B verify_symplectic.py` | PASS |
| optimize | `python -I -O -B verify_symplectic.py` | PASS |
| warnings | `python -I -B -W error verify_symplectic.py` | PASS |

All three modes printed `PASS independent algebra, geometry, observed order and mutation classification`.

### Published-Coefficient Audit

`python -I -B -W error audit_published.py` output matches `published_receipt.txt` byte-for-byte (cmp: OK).

### C Compile Check

All four C translation units compile clean with `gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror`:

| Source | Result |
|---|---|
| `bench.c` | COMPILE OK |
| `entropy.c` | COMPILE OK |
| `avf.c` | COMPILE OK |
| `fields_resolution.c` | COMPILE OK |

### SHA256 Manifest

`sha256sum -c SHA256SUMS`: **0 failures** across all 40 files.

### Apros Gate (--dupes --strict)

| File | Result | Failures | Warnings |
|---|---|---|---|
| `README.md` | PASS | 0 | 3 (A8 paragraph-length) |
| `REPORT.md` | PASS | 0 | 55 (A8 paragraph-length) |
| PR body (local) | PASS | 0 | 2 (A8 paragraph-length) |
| PR body (live, fetched back) | PASS | 0 | 2 (A8 paragraph-length) |

### Hygiene Grep (staged tree)

| Pattern | Hits |
|---|---|
| Internal IDs (door38, LPI-, SOP-, CS-, KG-, Track S, EXP-Q, sprint_dec, codex_ultra_blitz) | 0 |
| Model/CLI names (astra, ultra, codex, vibe, blitz, gemini, claude, opus) | 0 |
| Host paths (/home/, /Users/) | 0 |
| Em dashes (U+2014) | 0 |
| Spaced en dashes | 0 |
| Spaced double hyphens | 0 |
| Compiled binaries (.o, ELF) | 0 |
| `__pycache__` / `.pyc` | 0 |

## File Renames

| Original | Staged |
|---|---|
| `bench_door38.c` | `bench.c` |
| `verify_door38_symplectic.py` | `verify_symplectic.py` |
| `DOOR38_SYMPLECTIC_CONTINUUM_REPORT.md` | `REPORT.md` |
| `DOOR38_COMMON_H` include guard | `PROCESSED_SYMPLECTIC_COMMON_H` |
| `DOOR38_FIELDS_H` / `DOOR38_GRID` | `PROCESSED_SYMPLECTIC_FIELDS_H` / `FIELD_GRID_SIZE` |

## Excluded Files

- `astra_ultra_door38.log` (internal orchestration log)
- `vibe_physics0_pr.log` (internal log)
- `DOOR38_ARTIFACTS.zip` (duplicate archive)
- `DOOR38_SYMPLECTIC_CONTINUUM_REPORT.html` (generated HTML)
- `context.md` (internal context with SOP references)
- `assemble.py`, `reader.py`, `seal.py` (packaging tools with internal references)
- Intermediate section `.md` files (overview, theory, experiments, fields, extensions, entropy, reproduction)

## Cleanup

Staging directory `$HOME/.cache/pr_stage/physics0-door38/` removed after PR verification. Confirmed: directory no longer exists.
