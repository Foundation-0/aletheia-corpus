# MATH0 PR Receipt: High-Distance CSS qLDPC Exact-Distance Study

## PR

- **URL:** https://github.com/Foundation-0/math0/pull/466
- **Branch:** `feat/high-distance-css-qldpc-exact-certificates`
- **Commit SHA:** `88eede6bee3f32e5d049af6789c08be5e07f69ab`
- **Directory:** `studies/qldpc-high-distance-exact-certificates/`
- **Files changed:** 85 files, 28,127 insertions

## Staging

- **Staged at:** `$HOME/.cache/pr_stage/math0_qldpc_high_d` (deleted after PR opened)
- **Cleanup:** confirmed, directory removed with `rm -rf`

## Headline Results Preserved

- 15 exact-certified Pareto-advancing CSS codes
- 12 at d >= 9, 9 exceeding kd^2/n > 10, 6 meeting both
- Highest score: [[150,30,11]] at kd^2/n = 24.2000 (w=8, q=7)
- Maximum distance: [[132,2,14]] at d=14 (w=5, q=5)
- Scope: code distances d_X = d_Z = d, two-layer locality radius 7, no circuit fault distance claimed
- Exact C ladder: 0.907350 CPU-s across all 30 minima
- Independent Python verification + 15/15 rc=0 official verifier receipts

## R4 3-Flag Verification

All three modes run with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`:

| Mode | Command | Exit | Output |
|---|---|---|---|
| Isolated | `python3 -I -B verify_css_qldpc_exact.py --mutations` | 0 | 15 JSONL lines |
| Optimized | `python3 -I -B -O verify_css_qldpc_exact.py --mutations` | 0 | byte-identical to isolated |
| Warnings-as-errors | `python3 -I -B -W error verify_css_qldpc_exact.py --mutations` | 0 | byte-identical to isolated |
| Standalone | `python3 -I -B verify_css_qldpc_exact.py --standalone` | 0 | 15 JSONL lines |

- Bare `assert` statements in verifier: **0** (AST-verified)
- Adversarial mutations rejected: **240** (16 per code x 15 codes)
- All three flag modes produce **byte-identical** output (verified with `cmp`)

## SHA256SUMS

- **Files checksummed:** 84
- **`sha256sum -c SHA256SUMS`:** 84/84 OK, 0 failures

## apros Gate (`--dupes --strict`)

| File | Result | Failures | Warnings |
|---|---|---|---|
| `README.md` | PASS | 0 | 9 (paragraph length, advisory) |
| `PROOF.md` | PASS | 0 | 4 (paragraph length, advisory) |
| PR title | PASS | 0 | 0 |
| PR body | PASS | 0 | 1 (paragraph length, advisory) |
| All 15 candidate notes | PASS | 0 | advisory only |
| `results/audit.txt` | PASS | 0 | 0 |
| `results/replay.txt` | PASS | 0 | 0 |
| `results/tiny_c.txt` | PASS | 0 | 0 |
| `results/tiny_python.txt` | PASS | 0 | 0 |
| `results/verifier_versions.txt` | PASS | 0 | 0 |

**Summary: 0 failures across all gated files.**

## Scrub Verification

```bash
git grep -iE 'door.?57|wave.?3|LPI-|SOP-|CS-[0-9]|Track S|KG-|/home/|shahid|codex|astra|vibe|mistral|gemini|claude|opus|EXP-Q|AUDIT-' -- studies/qldpc-high-distance-exact-certificates/
```

**Result: 0 hits.**

Additional checks:
- Em dashes (U+2014): **0** across all files
- `@`-mentions: **0** across all files
- Internal host paths: **0**
- Vendor/model/CLI names: **0**

## Exclusions (not staged)

- `astra_ultra_door57.log`, `door57_evidence.zip`, `door57_submissions.zip`
- Compiled binaries (`*.o`, executables), `__pycache__`, `*.pyc`
- `.work/` directory (upstream challenge checkout)
- Internal infrastructure scripts (`bundle.py`, `inventory.py`, `make_report.py`, `stage.py`, `writeups.py`, etc.)
- `cpm/`, `lp/`, `patches/` directories
- `STAGING.md`, `R4.txt`, `ARCHIVES_SHA256SUMS`, `selection.txt`
- Internal results subdirectories referencing excluded infrastructure
