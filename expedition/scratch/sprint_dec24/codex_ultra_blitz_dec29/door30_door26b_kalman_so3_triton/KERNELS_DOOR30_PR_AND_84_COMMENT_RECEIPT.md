# Kernels PR + #84 Comment Receipt

Date: 2026-12-29

## Part A: New PR on Moissanite-Labs/kernels

- **PR URL:** https://github.com/Moissanite-Labs/kernels/pull/85
- **Commit SHA:** `54f700f0e4e519acac5bf20d6cedac1757e3d585`
- **Branch:** `feat/kalman-csp1-so3-adjoint-triton` (from `origin/main`)
- **Title:** Kalman CSp(1) SO(3) adjoint Triton kernel with live RTX 3080 results
- **Study directory:** `studies/kalman-csp1-so3-adjoint/` (20 files)

### Files committed

| File | Source | Notes |
| --- | --- | --- |
| `triton_csp1_scan.py` | `triton_csp1_scan.py` | Unchanged (already clean) |
| `triton_kalman_csp1_scan.py` | `triton_kalman_csp1_scan.py` | Unchanged (already clean) |
| `controls.py` | `door30_controls.py` | Renamed, docstrings cleaned |
| `models.py` | `door30_models.py` | Renamed, imports fixed |
| `data.py` | `door30_data.py` | Renamed, docstrings cleaned |
| `groups.py` | `door30_groups.py` | Renamed, docstrings cleaned |
| `exact.py` | `door30_exact.py` | Renamed, imports fixed |
| `meter.py` | `door30_meter.py` | Renamed, docstrings cleaned |
| `tasks.py` | `door30_tasks.py` | Renamed, imports fixed |
| `verify_cpu.py` | `verify_door30_cpu.py` | Renamed, imports fixed |
| `verify_kernels.py` | `verify_door30_kernels.py` | Renamed |
| `verify_pilot.py` | `verify_door30_pilot.py` | Renamed, imports fixed |
| `run_gpu_bench.py` | `run_door30_gpu_bench.py` | Renamed, FILES/GATES updated |
| `PREREG.md` | `PREREG_DOOR30.md` | Cleaned of all internal IDs |
| `README.md` | New | apros 0/0 |
| `SHA256SUMS` | New | 19 entries |
| `receipts/r4_standard.json` | New | CPU R4 receipt |
| `receipts/r4_optimized.json` | New | Byte-identical to standard |
| `receipts/r4_werror.json` | New | Byte-identical to standard |
| `receipts/rtx3080_stage1_summary.json` | `gpu/STAGE1_VERDICT.json` | Scrubbed (361 KB, full) |

### Renames applied

- `door30_*` filename prefixes stripped
- `verify_door30_*` -> `verify_*`
- `run_door30_gpu_bench` -> `run_gpu_bench`
- `Control_Door26_OpenLoop_CSp1` -> `Control_OpenLoop_CSp1`
- `KG-1..5` -> `G1..5`
- `PREREG_DOOR30.md` -> `PREREG.md`
- All `Door 23/26/26B/30` docstring/comment references removed
- All module import paths updated

### CPU R4 3/3 verification

```
CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -I -B verify_cpu.py       -> exit 0, PASS
python3 -I -O -B verify_cpu.py    -> exit 0, PASS
python3 -I -B -W error verify_cpu.py -> exit 0, PASS
cmp standard optimized  -> IDENTICAL
cmp standard werror     -> IDENTICAL
```

Result SHA-256: `158ccfb5aa6302398d199d30116b62488ae8cfa708a4f3c9304e8d30588e19cb` (all three modes).

Key numerical results (identical to original):
- FP64 Riccati residual: 3.33e-16
- FP64 forward vs sequential: 1.78e-15
- FP64 autograd vs sequential: 2.05e-15
- FP64 analytic reverse: 1.78e-15
- Causal leak: 0.0
- Bare assertions: 0
- Result: PASS

The only diff from the original R4 receipt is the arm name string `Control_Door26_OpenLoop_CSp1` -> `Control_OpenLoop_CSp1` in the architectures and model_leak dicts. All parameter counts, hashes, and numerical values are unchanged.

### Hygiene grep (0 hits)

Pattern: `Door 26|Door 28|Door 30|door30|LPI-|SOP-|CS-|KG-|/home/`
Result: **0 matches** across all 20 committed files.

Additional patterns also checked (0 hits): `Door 23|Door 26B|door26|door28|door23|DOOR|CLOUD-|Track S|EXP-Q|Control_Door26|PREREG_DOOR|__pycache__|astra_ultra`

### apros gate results

| File | Command | Result |
| --- | --- | --- |
| `README.md` | `--dupes --strict` | **0 failures, 0 warnings** |
| PR body | `--dupes --strict` | **0 failures, 0 warnings** |
| `PREREG.md` | `--dupes --strict` | 0 failures, 4 warnings (A8 paragraph-length, advisory only) |

### Not committed (per mission rules)

- `data/*.parquet` (7.5 MB WikiText-2 snapshot, hashes recorded in SHA256SUMS and receipt)
- `astra_ultra_door30.log`
- `__pycache__/`

## Part B: Comment on Moissanite-Labs/kernels#84

- **Comment URL:** https://github.com/Moissanite-Labs/kernels/pull/84#issuecomment-8194089618
- **Gate result (local):** 0 failures, 0 warnings (`--dupes --strict`)
- **Gate result (live, fetched back):** 0 failures, 0 warnings (`--dupes --strict`)
- **Automated posting line:** Not repeated (PR #84 body already carries it, once per thread)

### Numbers reported (from door28 `gpu/STAGE1_VERDICT.json`)

| Claim | Value | Source |
| --- | --- | --- |
| `z21_q` at m=1 | 0.974x | projections[1] (depth=8) |
| `z21_q` at m=16 | 0.852x | projections[2] |
| `z21_q` at m=256 | 0.412x | projections[3] |
| `z21_q` at m=1024 | 0.285x | projections[4] |
| `zorn_q` at m=1 (depth=8) | 2.140x, 21/21 wins | projections[1] |
| `zorn_q` cold pass (depth=1, m=1) | 1.664x, 21/21 wins | projections[0] |
| `zorn_q` at m=16 | 1.308x, 21/21 wins | projections[2] |
| quantized vs raw FP16/BF16 (m=1, depth=8) | 2.072x, 21/21 wins | projections[1] |
| CSp(1) scan vs doubling at L=129 | 20.2x (295.0 vs 5,949.2 us) | scan[0] |
| CSp(1) scan vs doubling at L=1024 | 22.6x (329.7 vs 7,437.3 us) | scan[1] |
| CSp(1) scan vs doubling at L=2048 | 33.2x (325.6 vs 10,818.6 us) | scan[2] |
| `rank_bmm` vs free at m=1024 | 1.153x (3,955.6 vs 4,561.9 us) | training[1] |

### Staging cleanup

- `$HOME/.cache/pr_stage/kernels-kalman-csp1/` deleted completely
- `$HOME/.cache/pr_stage/transform_study.py` deleted
- `$HOME/.cache/pr_stage/pr_body.md` deleted
- `$HOME/.cache/pr_stage/comment_84.md` deleted
- `$HOME/.cache/pr_stage/` is now empty
- No `/tmp` used for git staging