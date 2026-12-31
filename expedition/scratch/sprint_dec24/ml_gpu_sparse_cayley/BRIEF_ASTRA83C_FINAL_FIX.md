# Surgical CPU-Only Final Polish (`ASTRA-83C`) — Close Single Delta P1-6 + Residual Regex

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley`
Execution mode: **STRICTLY CPU-ONLY** (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--jobs 2`).

## Context
Blinded delta re-audit (`AUDIT_ASTRA83B_DELTA_VERDICT.md`, SHA `dfa371ef0fd1`) closed ALL 10 prior items (`5 P1 + 5 P2`) with `P0: 0, P2: 0`, and surfaced exactly **ONE** open finding (**P1-6**, inconsequential/redundant) plus one trivial residual regex observation. Your job is to close P1-6 and the residual regex cleanly so the delta-2 audit achieves `PASS | P0: 0 | P1: 0 | P2: 0`.

## STRICT CUSTODY INVARIANT (FAIL-CLOSED)
You MUST NOT modify, regenerate, or touch any of the 4 empirical GPU result files. Before finishing, verify their SHA-256 digests are **100% BYTE-IDENTICAL**:
- `GROUP_OOD_GPU.json`: `9ebe1557e1acfcaa7c1611663b3f9ab21052e85a764d18307673f2b23296d81d`
- `LM_RACE_GPU.json`: `fd0f5600c4fa901dbe82ef4eaaa7674383c13d74e43ce49a5c2c1a7d589f4eaf`
- `TRITON_GPU_BENCH.json`: `da9c6a3f59baeaa3128fcc05d2d0a61d2680621479c47018fdf98c873d056e6c`
- `curves.svg`: `a02582687f9fed211eb41c1ef70f8d1b4319cd985ab7e750d2a15b3201caee6b`

## Exact Fixes Required

### 1. Close `P1-6 (new)` in `verify_matching_cayley.py:338-341` and `mutate_matching_cayley.py`
Read `AUDIT_ASTRA83B_DELTA_VERDICT.md` lines 210-245 and `verify_matching_cayley.py` lines 320-355.
- Root cause: `check("obstruction", exceeds_block(first) and not exceeds_block(first-1))` had two weakened-conjunct survivors (`first-1 -> first-2` or `first-3`, and `first -> first+1`) because `first = n-1` satisfies `n-1+1 > n-2` and `n-1-2 <= n-2`.
- Fix in `verify_matching_cayley.py`: Replace the helper + redundant two-conjunct test with a single minimal, non-redundant exact pin derived directly from `degrees`:
  ```python
  block_cap = n - 2
  first = min(i for i in degrees if i > 1)
  check("obstruction", first == block_cap + 1)
  ```
  Verify mentally and by test that mutating `block_cap` (`n - 2` -> `n - 1` or `n - 3`), mutating `first == block_cap + 1` (`+ 1` -> `+ 0` or `+ 2`, or `first` -> `first + 1` or `first - 1`), or mutating `i > 1` (`i > 0` or `i > 4`) ALL immediately fail `verify_matching_cayley.py`! Keep the check tag name `"obstruction"` and exact check count (`obstruction=2`) unchanged (`183,728` total checks unchanged, unless you have a compelling reason — keeping `183,728` identical avoids touching unrelated counts).
- Fix in `mutate_matching_cayley.py`: Update any existing `obstruction` mutant(s) to target the repaired expression and add explicit mutants covering `block_cap` shift (`n - 2` -> `n - 1`, `n - 3`), offset shift (`block_cap + 1` -> `block_cap + 2`, `block_cap`), and `first` shift (`first` -> `first + 1`, `first - 1`), confirming 100% kill rate!

### 2. Close Residual Observation #1 in `run_r4.py`
- Extend the `LEAK` regex in `run_r4.py` so it catches hyphenated/underscored `pre-reg` / `pre_reg` in addition to `prereg-` / `prereg_` (e.g. `r"\bpre[-_]?reg[-_]\w+"` or `r"\bpre[-_]?reg\b"` — make sure ZERO false positives occur on all existing bundle text, especially legitimate English prose if any). Check `run_r4.py`'s synthetic leak self-test and add a synthetic `pre-reg` / `pre_reg` probe to confirm it catches it cleanly.

### 3. Sync Counts in Report / Manuscript (Only if Mutant Count Changed)
- Check `ASTRA83_SPARSE_CAYLEY_GPU_REPORT.md` and `MANUSCRIPT.md` for any mention of the exact mutant count (was `49/49`) and update it cleanly if the mutant count increased (keep zero internal IDs, zero host paths, zero model/vendor/CLI names, zero em/en dashes in `MANUSCRIPT.md`).

### 4. Re-seal & Verify Everything
- Run:
  1. `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2`
  2. `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`
  3. `sha256sum -c SHA256SUMS.txt` (must be `15/15 OK`)
  4. Verify all 4 protected GPU files match the EXACT digests above!
  5. Verify `find . -name __pycache__ -o -name "*.pyc"` is empty (`PYCACHE=0`).
  6. Test at least 4 fresh direct mutations on the new `obstruction` check (`first+1`, `first-1`, `n-3`, `block_cap+2`) on a `/tmp` copy and delete the `/tmp` copy afterwards, recording the kill confirmation in the receipt.

## Deliverable
Write a concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley/REPAIR_ASTRA83C_RECEIPT.md` documenting:
- Exact diff summary for P1-6 and residual #1
- Confirmation that all 4 GPU custody SHA-256 hashes are byte-identical
- Exact new `run_r4.py --check --jobs 2` output (check count, mutant kill count, usage tests, `PYCACHE=0`)
- Direct `/tmp` mutation kill verification for the new `obstruction` check
- Full 15-file `SHA256SUMS.txt` verification status.
