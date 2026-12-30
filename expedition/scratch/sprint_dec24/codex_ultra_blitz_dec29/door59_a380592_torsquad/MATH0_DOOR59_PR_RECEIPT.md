# MATH0 PR Receipt: A380592(11) + Torsquad Certificates

## PR

- **URL:** https://github.com/Foundation-0/math0/pull/465
- **Commit SHA:** `2963a3f41174d3c08b50819bfabe2a12cc6c05ae`
- **Branch:** `feat/a380592-n11-and-torsquad-certificates`
- **Title:** Add A380592(11) exact extension and quadratic-field torsion certificates

## Directory in Foundation-0/math0

`studies/a380592-torsquad-certificates/`

## R4 3-Flag Parity Results

All three modes executed with `PYTHONDONTWRITEBYTECODE=1`, exit code 0, byte-identical stdout (SHA256: `d94e6326884458b7c5b2a5c8f41f2db7eb0b788d594e3c56f044e078f192fdb6`, 2513 bytes), matching the archived `R4.txt`:

| Mode | Exit | Stdout SHA256 | Matches R4.txt |
|------|------|---------------|----------------|
| `python3 -I -B` | 0 | `d94e6326...f192fdb6` | Yes |
| `python3 -I -O -B` | 0 | `d94e6326...f192fdb6` | Yes |
| `python3 -I -B -W error` | 0 | `d94e6326...f192fdb6` | Yes |

- Bare `assert` statements in verification logic: **0**
- Semantic fault injections rejected: **20/20**
- `run_r4.py` exit code: **0**

## SHA256SUMS

`sha256sum -c SHA256SUMS`: **54/54 files OK** (100% pass).

## Apros Prose Gate

`verify_apros_gate.py --dupes --strict` results:

| File | Exit | Failures | Warnings (A8 only) |
|------|------|----------|--------------------|
| `README.md` | 0 | 0 | 7 |
| `CURVES.md` | 0 | 0 | 6 |
| `hunt/README.md` | 0 | 0 | 3 |
| `inventory/README.md` | 0 | 0 | 4 |
| `targeted/extra212.md` | 0 | 0 | 3 |
| `tournament/PROOF.md` | 0 | 0 | 5 |
| PR body (live, fetched back) | 0 | 0 | 2 |

All A8 findings are paragraph-length warnings (non-blocking). Zero A1-A7 failures on all prose files.

Note: `inventory/inventory_curves.json` has 2 A7 duplicate-URL findings. This is a machine-readable data file where the same source paper URL legitimately appears for multiple curve entries. It is not prose and is not subject to the duplicate-reference prose rule.

## Secret / Host-Path / Internal-ID Grep

Pattern: `/home/|shahid|expedition/scratch|Door 59|door59|Door59|LPI-|SOP-|CS-|KG-|Track S|EXP-Q|AUDIT-|codex|astra|vibe|mistral|gemini|claude|opus|—`

- Staged files (working tree): **0 hits**
- `git diff --cached` (staged diff): **0 hits**

## Staging Directory Removed

 `$HOME/.cache/pr_stage/math0_a380592_torsquad` deleted with `rm -rf`. Confirmed no longer exists.

## Exclusions Applied

- `astra_ultra_door59.log` (session log)
- `Door59.zip` (binary archive)
- `STAGING.md` (internal guidance; replay instructions folded into README.md)
- `vibe_math0_door59_pr.log` (session log)
- No `.pyc` / `__pycache__` present

## Renames Applied

- `DOOR59_A380592_TORSQUAD_REPORT.md` -> `README.md`
- `verify_door59_exact.py` -> `verify_a380592_exact.py`
- Internal references in `record_reductions.py` and `run_r4.py` updated to match

## Scrubbing Applied

- `Door 59` / `door59` / `Door59` removed from titles, docstrings, filenames
- `·` (U+00B7 middle dot) replaced with `:` in headings
- `—` (U+2014 em dash) replaced with `-` in `inventory/README.md` table cells and `inventory/links.json` titles
- `’` (U+2019) replaced with `'` in `inventory/README.md`
- `STAGING.md` reference removed from README.md; replaced with inline replay instructions
