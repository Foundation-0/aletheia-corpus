# KERNELS PRECAST 64K SHIP RECEIPT

## PR

- URL: https://github.com/Moissanite-Labs/kernels/pull/98
- Branch: `feat/complexspinor-precast-bf16-64k` (from latest `origin/main`)
- Commit: `66af47deb4fabd90e49e01abdc63c51284cdc76e`
- Study directory: `studies/complexspinor-precast-bf16-64k/`
- State: OPEN

## Package

- Files: 83 (82 sealed in `SHA256SUMS` plus `SHA256SUMS` itself)
- Total size: 576,112 bytes (well under the 2 MiB cap)
- WEIGHTS=0: no `.npz`/`.pt`/`.pth`/`.bin`/`.safetensors`/`.onnx`/`.so`/`.cubin`/`.ptx`/`.ttir`/`.ttgir`/`.llir`/`.gz`/`.log`, no `build/`, `inputs/`, `raw/`, `snapshots/`, `weights/`, no `__pycache__`
- `DEVICE_OPS.csv` (3 MB) omitted, replaced by compact `DEVICE_OPS_SUMMARY.csv`; `FP32_ROWS.csv` (40 KB) included
- `PREREGISTRATION.json` / `LOCK.json` shipped as sanitized public copies with recomputed seals; original receipts documented inside the files, in `REPORT.md`, `REPRODUCE.md` and `TEST_OPEN.json`: plan `82d24569311103d126368043d83bd7e5dd6ab301dc2cf44a9c914858b9bb8b98`, decision `696350f619babc4cc8ac51fbc049ee3724848c85f4034386c643f436b91a0169`

## Verification results

- `verify_study.py` (pure stdlib, AST-checked): recomputes all pooled serving rates from `SERVING.csv`, 15/15 pooled strict wins vs A and vs A-precast, 3/3 per-seed wins at all 5 batch sizes, B=1 5,188.7 tok/s, B=128 386,998.5 tok/s, 64.55x tok/s and 83.41x tok/J vs A-precast; pre-cast parity 0 diffs / 67,104 bytes and 0/15 hidden/logit/cache for both NL5-precast and cal2-precast; FP32 divergence 1,761 (NL5) and 1,929 (cal2) of 22,368; calibration lock (cal2 w15d1 at 1,115 < 1,118, shortfall 3, 0/10 both grids, NL5 10/10 both); 16K/32K/64K accuracy (95.31/93.06/16.75 NL5, 62.67/61.02/63.63 cal2) and 64K FIFO attribution (193+906=1,099/1,152 = 95.40%, 6,302 evictions, 17,990/18,432 facts, 1,152/1,152 questions, 0 cal2 evictions, 75,497,472 positions 0 diffs); 11/11 workers clean teardown; 0 bare asserts; stdlib-only imports.
- `mutate_study.py`: 64 attempted, 64 killed, 0 survivors across 64 distinct in-memory families (serving pools, parity, FP32, calibration lock, 64K FIFO, evictions, worker teardown, manifest/seal integrity, hygiene, source scans).
- 3x R4 parity on BOTH tools (`-I -B`, `-I -O -B`, `-I -B -W error`, plus `CUDA_VISIBLE_DEVICES=""`): exit 0, 0 stderr bytes, byte-identical stdout, matching `R4.json`:
  - `verify_study.py`: 795 bytes, SHA-256 `ee35802648a3e87b9cbf94c4e0b38dad4962dc03097c5b46d07f56268d92e34d`
  - `mutate_study.py`: 1,505 bytes, SHA-256 `648de19f7972dda2a147189f6f9d7c10d7e7be98455c5b91c3751eeaa56fd26a`
- Re-run after final `SHA256SUMS` seal: identical digests.

## Gates

- apros gate (`verify_apros_gate.py --dupes --strict`): 0 failures, 0 warnings on `README.md`, `REPORT.md`, `REPRODUCE.md`, the staged PR body, AND the live PR body re-fetched via `gh pr view 98 --json body`.
- Zero-leak scan: 0 hits across all 83 staged files and across the fresh clone (host paths, internal IDs case-insensitive, em/en dashes, @-mentions in prose, forbidden suffixes/dirs). Live PR body: 0 hits, ends with the required line `Posted via an automated research workflow on behalf of ahrazzle.`

## Fresh-clone verification

- `git clone --depth 1 --branch feat/complexspinor-precast-bf16-64k` into `$HOME/.cache/pr_stage/kernels_precast_64k_verify/`
- `sha256sum -c SHA256SUMS`: 82/82 OK
- 3x R4 on both tools in the fresh clone: byte-identical digests (`ee358026...` verify, `648de19f...` mutate), 0 stderr, exit 0, matching `R4.json`
- Leak scan on fresh clone: CLEAN, 83 files, 0 leaks

## Cleanup

- Both staging directories deleted: `$HOME/.cache/pr_stage/kernels_precast_64k` and `$HOME/.cache/pr_stage/kernels_precast_64k_verify` (confirmed absent)
- Source directory left untouched (read-only): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra38_gpu_precast_pareto_64k`

## Notes

- `MUTATIONS.json` and `R4.json` describe the standalone staged suite (64 families), not the larger raw-evidence campaign of the source study; this is documented in `REPRODUCE.md`.
- `publication.py`, `chart.py`, `rebuild.py`, `register.py`, `worker.py`, `guard.sh`, `reproduce.sh` are the source study's release machinery, staged after sanitization; they reference raw evidence that is not distributed and are not part of the standalone verification path (documented in `REPRODUCE.md`).
- Reference prior work cited in prose: kernels#96 and kernels#97.
