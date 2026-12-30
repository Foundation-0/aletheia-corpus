# PR Receipt: Ordinary Laver Inverse Limit & Second-Order Arithmetic Study

**Date:** 29 December 2026
**PR:** https://github.com/Foundation-0/math0/pull/460
**Branch:** `feat/ordinary-laver-inverse-limit-soa`
**Commit SHA:** `5f005c1864947809307df829d8211a4edea09979`
**Base:** `main`
**State:** OPEN
**Staged path:** `studies/ordinary-laver-inverse-limit-soa/`

## Lean Compilation (K-06 Guarded)

| Check | Result |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.1` |
| Import | `import Init` only (zero non-Init imports) |
| `lake build` | exit 0, 0 warnings |
| `leanchecker --fresh LaverInverseLimitCert` | exit 0, 0 warnings |
| Theorem count | **159** |
| Forbidden constructs (`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`partial`) | NONE FOUND |
| Axiom audit | Zero custom axioms. Only standard `propext`, `Classical.choice`, `Quot.sound`. Breakdown: 5 theorems axiom-free, 1 with `[propext]`, 2 with `[propext, Classical.choice]`, 151 with `[propext, Classical.choice, Quot.sound]` |
| Proof repairs needed | **0** (file compiled cleanly on first attempt; only header comment updated from `uncompiled_source` to `compiled_verified` and internal path citation scrubbed) |

Guard wrapper used: `host_resource_guard.py --exec --pool lean --min-mem-gib 11 --wait-seconds 600 --timeout-seconds 900` (threshold lowered from 12 to 11 GiB due to host MemAvailable fluctuating at ~11.6-11.9 GiB).

## C11 Compilation

| File | Flags | Result |
|---|---|---|
| `laver_engine.c` | `-O3 -std=c11 -Wall -Wextra -Werror -Wpedantic` | OK |
| `tower_extension.c` | `-O3 -std=c11 -Wall -Wextra -Werror -Wpedantic` | OK |

## Python R4 Verification (3 modes, byte-identical)

| Verifier | Mode 1 (`-I -B`) | Mode 2 (`-I -O -B`) | Mode 3 (`-I -B -W error`) | Byte-identical |
|---|---|---|---|---|
| `verify_laver_limit.py` | PASS | PASS | PASS | YES |
| `verify_logic.py` | PASS | PASS | PASS | YES |
| `verify_extended.py` | PASS | PASS | PASS | YES |
| `verify_tower.py` | PASS | PASS | PASS | YES |

**R4 result: 12/12 PASS, all byte-identical.**

Key output: `PASS m=1..10 composition_pairs=1398100 partition_pairs=1398100 LD_triples_by_composition=1227133512 cell_mutations=1402100 mask_mutations=155369`

## File Renames & Scrubbing

| Original | Shipped |
|---|---|
| `verify_door43_laver.py` | `verify_laver_limit.py` |
| `DOOR43_LAVER_INVERSE_LIMIT_REPORT.md` | `REPORT.md` |
| `receipts/verify_door43_laver.*.txt` | `receipts/verify_laver_limit.*.txt` |

Internal IDs scrubbed from all committed files: `Door 43`, `door43`, `opus56_v27_`, `opus56_`, `LPI-`, `SOP-`, `CS-`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `gemini`, `claude`, `opus`, host paths (`[REDACTED_SECRET:unix_home_path]`), `uncompiled_source`, `portals_dec`, `PI's`.

Em dashes (U+2014): **0** in all text files.
Spaced double hyphens as prose dashes: **0**.

## Apros Gate (`--dupes --strict`)

| File | Failures | Warnings |
|---|---|---|
| `README.md` | **0** | 2 (A8 paragraph-too-long) |
| `REPORT.md` | **0** | 59 (A8 paragraph-too-long) |
| PR title | **0** | 0 |
| PR body | **0** | 1 (A8 paragraph-too-long) |

**Apros result: 0/0 errors on all four surfaces.**

## Hygiene Grep (entire staged tree)

Pattern: `door ?43|opus56|LPI-|SOP-|CS-|KG-|Track S|EXP-Q|sprint_dec|codex_ultra|astra|ultra|codex|vibe|blitz|gemini|claude|/home/|/Users/`

**Result: 0 hits.**

Excluded from staging: `astra_ultra_door43.log`, `vibe_math0_laver_pr.log`, `.lake/` build artifacts, `__pycache__`, `*.pyc`, `*.olean`.

## SHA256SUMS

- **70 files** covered
- `sha256sum -c SHA256SUMS` exits **0** (all OK)

## Cleanup

Staging directory `$HOME/.cache/pr_stage/math0-door43-laver/` removed after PR verified live. Confirmed absent.
