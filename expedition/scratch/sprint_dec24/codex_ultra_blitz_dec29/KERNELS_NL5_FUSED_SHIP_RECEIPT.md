# Ship receipt: fused single-kernel CUDA NL5 study

## Live PR

- URL: https://github.com/Moissanite-Labs/kernels/pull/97 (state: OPEN)
- Branch: `feat/complexspinor-fused-nl5-cuda-kernel`
- Commit: `a4276ac9e272df9ecc1368a545cf60b2e217517e`
- Directory: `studies/complexspinor-fused-nl5-cuda-kernel/`
- Files: 61, total size 476K, largest file well under 1 MB
- WEIGHTS=0: no `.pt/.pth/.bin/.safetensors/.ckpt/.npz/.npy/.so/.o/.a/.log`, no `build/`, no `raw/`, zero files over 2 MB
- Prior study referenced once in README and PR body: `Moissanite-Labs/kernels#96`

## Source-tree audit (CPU-only, `CUDA_VISIBLE_DEVICES=""`)

- `sha256sum -c SHA256SUMS`: all entries OK, exit 0.
- 3x R4 parity on `verify_astra36_gpu.py`: byte-identical stdout (693 bytes) under `-I -B`, `-I -O -B`, `-I -B -W error`, 0 stderr bytes, digest `44c8beed491c73fa46fa6ef7823a7d801eaa9aff7bba95b21b645a2b15c39b28`, matching `R4.json`.
- 3x R4 parity on `mutate_astra36_gpu.py`: byte-identical stdout (735 bytes), 0 stderr, digest `6b013541ae478f92265675ac05c09abf4074921e07d4dc22a42265b51357f188`, matching `R4.json`. Sealed `run_r4.py` re-check passed with no drift.
- Static audit: `nl5.cu`, `fused.py`, `decode.py`, `online.py`, `router.py`, `memory.py`, `inference.py`, `calibration.py` carry no hardcoded entity lists, relation dictionaries, templates, regexes, or gold offsets; kernel parameter offsets chain to exactly 19,689 FP32 params (0 B core bloat).
- Headline numbers cross-checked against `SERVING.csv`, `POOLED.csv`, `PARITY.csv`, `PROBES.csv`, `STREAMING.csv`, `LONG.csv`, `ARCHIVE.csv`, `CALIBRATION.csv`, `PRECAST.csv`, `WIKI.csv`, `TRAIN_CHECK.csv`, `WORKERS.csv`, `DECISIONS.json`, `SPLITS.csv`, `MUTATIONS.json`: 15/15 fused wins; B=1 3,905.9 tok/s, +7.27 us, 2.58x unfused, 1.45x A; B=128 317,083.1 tok/s, 53.36x A, 39.83 vs 4,132.27 MiB, 5,131.63 vs 74.54 tok/J; 0 parity diffs (22,368 positions/channel, 7,680 probes, 315 shared rows, 2,654,964 streaming positions); 16K 1,093/1,152 and 32K 1,058/1,152; cal 664 to 1 writes, 61 to 0 queries, 12,654 to 38 off-gold, 106 to 0 evictions, 1,115/1,152 and 1,104/1,152, 186/192 four-hop, 690/768 8K passive miss; precast 4,340,224 bytes, 6/6 byte-identical. All matched.

## Staged verifier results

- `verify_fused_nl5_cuda_kernel.py`: 23 checks, all pass; 3x R4 stdout digest `61b04fe8de775858...` (full digest in staged `R4.json`), identical across `-I -B`, `-I -O -B`, `-I -B -W error`, 0 stderr, 0 bare asserts (AST check).
- `mutate_fused_nl5_cuda_kernel.py`: 36 attempted, 36 killed, 0 survivors across 36 families (serving, pooled, parity, probes, streaming, long, archive, decisions, causal, calibration, precast, training, wiki, workers, mutations ledger, R4, splits, preregistration seal, manifest, kernel params, kernel string literal, python lexicon, python gold offset, python syntax); 3x R4 stdout digest `7d73d0abc450ae5f...`, identical across flag sets, 0 stderr, 0 bare asserts.
- `sha256sum -c SHA256SUMS`: 100% OK (60 entries + manifest).

## apros gate (0 failures, 0 warnings on every file)

- `README.md`: 0/0. `REPORT.md`: 0/0. `CALIBRATION.md`: 0/0. `REPRODUCE.md`: 0/0.
- Staged PR body: 0/0. Re-fetched live PR body: 0/0, leak scan clean, 0 `@`-mentions, ends with the required line `Posted via an automated research workflow on behalf of ahrazzle.` (live body identical to staged except a trailing newline added by GitHub).

## Zero-leak scans

- Staged directory and PR body: 0 hits for host paths, usernames, internal sprint/track/agent/model/vendor/CLI names, em dashes, en dashes. `@`-mention scan: 0 hits in `.md` files, PR body, and all non-Python files (Python hits are decorators only).
- Sanitizations applied at staging: sibling archive paths in `design.py`/`inference.py` repointed to public/local paths; internal codenames in `PREREGISTRATION.json` replaced with descriptive phrases (seal recomputed over the sanitized copy, documented in `REPRODUCE.md` and `REPORT.md`); chart title in `SERVING_NL5.svg` renamed; `R4.json` regenerated for the staged verifiers. `DEVICE_OPS.csv` (1.2 MB) omitted for size; weights, raw dumps, logs, and internal report/brief files excluded.

## Fresh-clone verification (branch clone)

- `sha256sum -c SHA256SUMS`: 100% OK.
- 3x R4 on both tools: digests exactly match staged `R4.json` (`61b04fe8...`, `7d73d0ab...`), 0 stderr, exit 0.
- Mutation audit in fresh clone: 36/36 killed, 0 survivors.
- Zero-leak scan: clean. Forbidden extensions: 0. Files over 2 MB: 0. File count 61, 476K.

## Cleanup

All staging artifacts removed: `~/.cache/pr_stage/kernels_nl5_fused/`, `~/.cache/pr_stage/kernels_nl5_fused_verify/`, `~/.cache/pr_stage/kernels_nl5_fused_pr_body.md`, `~/.cache/pr_stage/live_pr_body.md`. Confirmed absent after removal.
