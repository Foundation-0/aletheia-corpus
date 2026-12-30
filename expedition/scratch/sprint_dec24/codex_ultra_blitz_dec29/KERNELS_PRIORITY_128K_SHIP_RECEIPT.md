# KERNELS PRIORITY 128K SHIP RECEIPT

## PR

- URL: https://github.com/Moissanite-Labs/kernels/pull/99
- Branch: `feat/complexspinor-priority-eviction-128k` (from fresh `origin/main`)
- Commit: `0e28ec3f42c03229f0c93f96f44ce140c3b580ae`
- Study directory: `studies/complexspinor-priority-eviction-128k/`
- State: OPEN

## Package

- Files: 80 (79 sealed in `SHA256SUMS` plus `SHA256SUMS` itself)
- Total size: 852,752 bytes (well under the 2 MiB cap; target band 700 KB to 1.2 MB)
- WEIGHTS=0: no `.npz`/`.npy`/`.pt`/`.pth`/`.bin`/`.safetensors`/`.onnx`/`.so`/`.o`/`.a`/`.cubin`/`.ptx`/`.ttir`/`.ttgir`/`.llir`/`.gz`/`.log`/`.pyc`, no `build/`, `inputs/`, `raw/`, `snapshots/`, `weights/`, `__pycache__/`, `.cache/`; enforced by `verify_study.py` hygiene checks and the independent leak scan
- `DEVICE_OPS.csv` (11,544 rows, 4.4 MB, SHA-256 `1dc7a49864b1e127e6670a67ec7f471bed174bc7d6a485824da6966a02c07507`) omitted, replaced by compact exact `DEVICE_OPS_SUMMARY.csv` (per-arm, per-batch min/median/max device op counts plus row totals); the raw row count and SHA-256 are documented in `REPORT.md` and `REPRODUCE.md` and pinned as constants in `verify_study.py`
- `PREREGISTRATION.json` shipped as a sanitized public copy (internal codenames replaced, seal recomputed); original plan hash `aa6128fbd39051997eb639d2ff093db08ebc69d60e09d6937b93c85ef9962013` documented inside the file, in `REPORT.md`, `REPRODUCE.md` and as the `plan` receipt in `LOCK.json`. `LOCK.json` and `TEST_OPEN.json` ship byte-identical to the originals; lock hash `2ed12e3af48f3a5c9a690531c84247b5d1440abea128e5a7141e5a9b7b705ca2` verifies against `LOCK.sha256` and `TEST_OPEN.json`
- Omitted as documented in `REPRODUCE.md`: raw evidence, logs, build/cache/snapshot dirs, the internal brief and supplement, the guarded host workflow scripts (`guard.sh`, `reproduce.sh`, `publish.sh`, host-path embedding), the rendering machinery (`chart.py`, `publication.py`, `rebuild.py`, `seal.py`) and the source raw-evidence verifier pair (replaced by the standalone tools)

## Verification results

- `verify_study.py` (pure stdlib, AST-checked, zero bare asserts, stdlib-only imports): recomputes every pooled serving rate from `SERVING.csv` into `POOLED.csv` (tokens, ns, joules, peak, ops, tok/s, us/step, MiB, J/tok, tok/J, board W, deltas, speedups), the 15/15 seed-batch and 5/5 pooled strict simultaneous wins of all five readers vs A-precast, B=128 headlines (FIFO-128 316,737.7 tok/s, 5,761.56 tok/J, 44.087 MiB vs A-precast 5,996.5 tok/s, 75.15 tok/J, 4,136.161 MiB; MINMARG-32 51.98x tok/s and 75.60x tok/J); all 16K/32K/64K/128K hit rates (FIFO-32 1,098/1,072/193/82; MINMARG-32 1,098/1,086/669/229; FIFO-128 and MINMARG-128 1,098/1,098/1,099/1,101 matching unlimited replay 1,098/1,098/1,099/1,101; TAU-MINMARG-32 equals MINMARG-32); write accounting (18,047 exact facts, 53,678 prose writes, 30,456 FIFO-32 vs 0 FIFO-128 evictions at 128K; 64K recoverable 193+906=1,099 of 1,152); suite and per-seed sum consistency; the discrete margin collapse (3/4/3 distinct values per seed, identical at every length; every `MARGINS.csv` mean/SD/type-7 quantile recomputed from `HISTOGRAM.csv`); tail crossovers (1,152/1,152 at 64K and 128K); relation retention (mentor 0.96%, partner 43.25%, friend 95.76% at 128K, 32 slots); adversarial tests (167/167 lower-margin hits updated and answered; overflow 96/120 and 96/144 at M=32 vs 120/120 and 144/144 at M=128; 0 drift on 2,446 eligible 32-slot and 4,608 128-slot prompts); archived grids (7,581/7,680 and 7,573/7,680, 10/10 G2, 22/22 G5, 240/240 exact cuts, 0 changes, all five readers, `GRIDS.csv` re-derived from `ARCHIVE.csv`+`G5.csv`; 2,160 exact cuts in `CUTS.csv`); fresh A-control replication (0/3,456, 0 diffs); prefill pooled from `TIMING.csv`; device-op summary cross-checked against `SERVING.csv`/`POOLED.csv`; serving parity (0 diffs in 67,104 bytes per reader, 335,520 total) and long replay parity (0 diffs in 283,115,520 positions per reader); 9 workers clean teardown (0 live bytes, <= 2 MiB post-exit); board energy 103,545.407 J / 28.7626 Wh (NVML board intervals only, host CPU/DRAM/PSU excluded); validation lock (22 candidates, 13 eligible, preregistered selection rule, delta_tau -5.767349720001221, chronology and receipts); `DECISIONS.json` cross-checks. Full mode also verifies `SHA256SUMS`, both seals, WEIGHTS=0 hygiene, zero bare asserts across all staged Python sources, stdlib-only imports, the `MUTATIONS.json` receipt, and the `R4.json`/`R4_STANDALONE.json` digests.
- `mutate_study.py`: 130 attempted, 130 killed, 0 survivors across 130 distinct in-memory families (serving, long-context, margins, relations, adversaries, archive, replication, parity, workers/energy, prefill, device ops, occupancy, lock, decisions, manifest, seals, hygiene, source scans).
- 3x R4 parity on BOTH tools (`-I -B`, `-I -O -B`, `-I -B -W error`, with `CUDA_VISIBLE_DEVICES=""`): exit 0, 0 stderr bytes, byte-identical stdout, sealed in `R4.json` and `R4_STANDALONE.json`:
  - `verify_study.py`: 1,532 bytes, SHA-256 `09b48d8d16b5d5ea591ef2e848ac1c4f949914aaf1c36fcd93eec94e7dda8e58`
  - `mutate_study.py`: 2,817 bytes, SHA-256 `e0eb417b03e6f162ab25f1b048d88a865863e846195e633d40f9cd16cc96d838`

## Gates

- apros gate (`verify_apros_gate.py --dupes --strict`): 0 failures, 0 warnings on `README.md`, `REPORT.md`, `REPRODUCE.md`, the staged PR body, AND the live PR body re-fetched via `gh pr view 99 --json body` (live body byte-identical to the staged body apart from a trailing newline added by GitHub).
- Zero-leak scan: 0 hits across all 80 staged files and across the fresh clone (host paths, usernames, internal IDs case-insensitive, em/en dashes and dash entities, @-mentions in prose, AI model/vendor/CLI names, forbidden suffixes/dirs). Live PR body: 0 hits; ends with the required line `Posted via an automated research workflow on behalf of ahrazzle.`

## Fresh-clone verification

- `git clone --depth 1 --branch feat/complexspinor-priority-eviction-128k` into `$HOME/.cache/pr_stage/kernels_priority_128k_verify/`
- `sha256sum -c SHA256SUMS`: 79/79 OK
- 3x R4 on both tools in the fresh clone: exit 0, 0 stderr, byte-identical stdout, digests matching the sealed receipts (`09b48d8d...` verify, `e0eb417b...` mutate); `run_r4.py` re-exercise of the sealed release passed
- Leak scan on fresh clone: CLEAN, 80 files, 0 leaks; no `__pycache__`/`.pyc`

## Cleanup

- Both staging directories deleted: `$HOME/.cache/pr_stage/kernels_priority_128k` and `$HOME/.cache/pr_stage/kernels_priority_128k_verify` (confirmed absent)
- Source directory left untouched (read-only): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra40_gpu_priority_eviction_128k`

## Notes

- `MUTATIONS.json`, `R4.json` and `R4_STANDALONE.json` describe the standalone staged suite (130 families), not the larger raw-evidence campaign of the source study; this is documented in `REPRODUCE.md`.
- The staged experiment sources are sanitized copies: sibling references point at `../prior-study/` (the public prior study), host-specific venv/guard paths were genericized or omitted with the workflow scripts, and one dataset-cache path in `models.py` was de-vendored.
- Reference prior work cited in prose: kernels#98 (appears once per document, enforced by the gate's `--dupes` mode).
- Honest negative result shipped prominently: the frozen nine-input hard-count event MLP collapses period-ended write margins to 3, 4 and 3 discrete values per seed, prose ties or beats exact facts on the margin score (1,152/1,152 crossover at 64K and 128K), which is why MINMARG-32 stopped at 58.07% / 19.88% and why continuous pre-argmax pointer-span confidence is the next architectural lever.
