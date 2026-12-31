# Ship PR Receipt: DAWG Tree LUT4 Decode Study

## PR

- URL: https://github.com/Moissanite-Labs/kernels/pull/111
- Branch: `feat/dawg-tree-lut4-decode`
- Head commit: `b2d8b618f73b7f1fbe94f105cc84edb251910574`
- Base: `main`
- Files changed: 54

## Issue #103 Comment

- URL: https://github.com/Moissanite-Labs/kernels/issues/103#issuecomment-8240943412
- Comment ID: 8240943412

## Quality Gates

### apros staged (0 errors, 0 warnings)

- `README.md`: PASS, 0/0
- `pr_body.md`: PASS, 0/0
- `issue_comment.md`: PASS, 0/0

Command: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>`

### apros live (0 errors, 0 warnings)

- Live PR body (fetched via `gh pr view 111 --json body`): PASS, 0/0
- Live comment body (fetched via `gh api .../issues/comments/8240943412`): PASS, 0/0

### Leak scan (0 hits)

Command: `rg -in "[REDACTED_SECRET:unix_home_path]|ASTRA-?71|LPI-|EXP-|SOP-|CS-|AUDIT-|gpt-6|codex|claude|opus|gemini|mistral|vibe|—|–" studies/dawg-tree-lut4-decode/`

Result: exit 1 (no matches) on both staged and fresh-clone copies.

### Weights check (0 files)

No `.safetensors`, `.bin`, `.pt`, `.gguf`, `.onnx` files in the study directory.

### File size check (0 files over 5 MiB)

Largest file is `receipts_gpu/metrics.json` at approximately 419 KiB. Total study size: 1.2 MiB.

### Junk file check (0 files)

No `.log`, `.tar.gz`, `.ruff_cache`, or `__pycache__` in the study directory.

### SHA256SUMS.txt

- Generated fresh covering all 53 files (excluding itself)
- Staged verification: `sha256sum -c SHA256SUMS.txt` RC=0
- Fresh-clone verification: `sha256sum -c SHA256SUMS.txt` RC=0

### Standalone reproducibility (CPU-only)

Command: `CUDA_VISIBLE_DEVICES="" python3 -I -B verify_dawg_prep.py`

Result: exit 0. All checks pass:
- SAM: 103 sequences, 1,226 prefixes, 41,603 substrings, 10,928 links
- Draft: 1,235 cases, 112 branched
- Rollout: 800 greedy, 800 stochastic, 356 root misses, 203 full-depth, 141 side paths
- Replay: 24 cases, 4,542 tokens, 10,933 arm steps
- Tile: 0 mismatches, 12,288 weights, 64 FP32 values
- Hybrid: 0 mismatches, 32 rows, 26 noncontiguous, torch 2.15.0+cpu
- Dry run: 24 tasks, 120 runs, 6,374 prompt tokens
- NVCC: 13 entries, RC 0, 0 warnings, 0 spills
- Bare asserts: 0 across 19 Python files

Command: `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4.py`

Result: exit 0. Both scripts produce identical stdout hashes across `-I -B`, `-I -O -B`, and `-I -B -W error` modes.

## Cleanup

- Staging directory `$HOME/.cache/pr_stage/kernels_dawg_tree_lut4/` removed after fresh-clone verification passed
- Fresh clone directory removed
- No clones left in `expedition/` directory
