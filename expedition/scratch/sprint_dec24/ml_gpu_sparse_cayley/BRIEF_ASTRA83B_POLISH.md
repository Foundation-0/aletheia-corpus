# Surgical CPU-Only Polish — Sparse Matching-Cayley GPU Study (Close ALL 5 P1 + 5 P2 Audit Items)

## Mission
The independent blinded cross-family audit (`AUDIT_ASTRA83_VERDICT.md` in this directory) confirmed **ZERO P0**, **ZERO JSON-to-manuscript/SVG transcription errors**, and verified all exact algebra, Triton kernel math, K1/K2/K3 experimental fairness, and the K3 fixed-rotation absorption explanation — returning **`PASS_WITH_FIXES | P0: 0 | P1: 5 | P2: 5`**.

Read the COMPLETE file:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley/AUDIT_ASTRA83_VERDICT.md`

Close **ALL 5 P1 items (`P1-1`..`P1-5`)** AND **ALL 5 P2 items (`P2-1`..`P2-5`)** strictly on **CPU ONLY (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`)** in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley`

## Strict Custody Rule on Raw GPU Data
- **DO NOT MODIFY** `TRITON_GPU_BENCH.json`, `GROUP_OOD_GPU.json`, `LM_RACE_GPU.json`, or `curves.svg`! Keep all 4 files **100% byte-identical** to preserve GPU data custody!

## Required Closures (Every Single P1 & P2)
1. **`P1-1` (`verify_matching_cayley.py:103`):** Pin expected exact check counts / coverage breadth internally inside `verify_matching_cayley.py` (including `d = 2..16`, `764` canonical subsets) so `range(2,17) -> range(2,16)` fails inside the verifier itself (not just in `run_r4.py` receipt comparison). Add targeted mutant to `mutate_matching_cayley.py` and confirm killed!
2. **`P1-2` (`verify_matching_cayley.py:256`):** Pin `A_6` (`n=6`) representation coverage internally inside `verify_matching_cayley.py` so `for n in [5,6] -> [5]` fails inside the verifier. Add targeted mutant and confirm killed!
3. **`P1-3` (`verify_matching_cayley.py:195`):** Pin the `79` distinct rational parameters count (`range(-8,9)`) internally inside `verify_matching_cayley.py` so `range(-8,9) -> range(-8,8)` fails inside the verifier. Add targeted mutant and confirm killed!
4. **`P1-4` (`verify_matching_cayley.py:95`, `pooled()`):** Add an explicit signed pooled-bracket identity check so reversing `bracket(e,f) -> bracket(f,e)` fails inside the verifier. Add targeted mutant and confirm killed!
5. **`P1-5` (`verify_matching_cayley.py:315`):** Derive the obstruction check directly from the pinned irrep degrees / assert the tight `n-2` threshold against a boundary counter-check so weakening `> n-2` to `> n-3` fails inside the verifier. Add targeted mutant and confirm killed!
6. **`P2-1` (Novelty tags):** Add honest explicit novelty tags (`N0` / `N1_prov`, zero `N2_prov`, noting nothing refereed) across `MANUSCRIPT.md` and `ASTRA83_SPARSE_CAYLEY_GPU_REPORT.md` (strictly preserving clean-room hygiene — zero model/vendor/CLI names or internal IDs!).
7. **`P2-2` (`bench_triton_cayley.py:_factor` `m=2` latent defect):** Fix `_factor` for `m == 2` (or explicitly validate `m >= 3` / handle the `m == 2` coinciding border contact cleanly!) and note in `MANUSCRIPT.md` that all recorded GPU timings used `d >= 64` (`m >= 16`). Note: confirm `bench_triton_cayley.py` still passes syntax & CPU unit checks (`python3 -I -B -m py_compile` with `PYTHONDONTWRITEBYTECODE=1` -> use `ast.parse` so zero `.pyc` is written!).
8. **`P2-3` (`triton_matching_cayley.py:76-80` schedule validation):** Validate that `idx` in `Matching.forward` (or on schedule construction / validation helper) genuinely forms disjoint perfect matchings (no repeated vertices per round, valid range `0..d-1`) so non-matching schedules cannot silently race, without altering behavior for valid `schedule()` inputs.
9. **`P2-4` (`run_r4.py` clean-room text & AST hygiene gate):** Extend `run_r4.py` to scan `MANUSCRIPT.md` and the report (`*_GPU_REPORT.md`, supporting both `ASTRA83_SPARSE_CAYLEY_GPU_REPORT.md` and `STUDY_GPU_REPORT.md`) for host paths, internal tracking IDs, and model/vendor/CLI names (using split string literals so `run_r4.py` passes its own gate!), and confirm zero leaks.
10. **`P2-5` (Provenance notes in `MANUSCRIPT.md`):** Explicitly clarify which operational details (`12,490` parquet rows, host guard thresholds, torch version, `2 MiB` post-run VRAM) came from the run harness/environment log rather than the 3 GPU JSON files, and add exact note on seed-dependent vs structural class coverage.

## Verification & Receipt
- Run CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`):
  - `python3 -I -B run_r4.py --write --jobs 2`
  - `python3 -I -B run_r4.py --check --jobs 2`
  - `sha256sum -c SHA256SUMS.txt` (15/15 OK)
  - Verify `TRITON_GPU_BENCH.json`, `GROUP_OOD_GPU.json`, `LM_RACE_GPU.json`, and `curves.svg` kept their EXACT original SHA-256 digests!
  - Verify `find . -name '__pycache__' -o -name '*.pyc'` is EMPTY (`0`).
  - Verify in `/tmp` (deleted after) that renaming `ASTRA83_SPARSE_CAYLEY_GPU_REPORT.md` -> `STUDY_GPU_REPORT.md` passes `run_r4.py --write --jobs 2` & `--check --jobs 2` cleanly!
- Write a concise item-by-item closure receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley/REPAIR_ASTRA83B_RECEIPT.md`
